#!/usr/bin/env bash
# Run in a configured isolated checkout. Verification stays local.
set -euo pipefail

usage() {
  echo "Usage: $0 LOG_DIRECTORY [--docker IMAGE] [--skip-build] [CONFIG ...]" >&2
  exit 2
}

[[ $# -ge 1 ]] || usage
mkdir -p "$1"
logs=$(realpath "$1")
shift
project=$(cd "$(dirname "$0")/.." && pwd -P)
cd "$project"

image=
check_build=1
configs=()
while (( $# )); do
  case "$1" in
    --docker) [[ $# -ge 2 ]] || usage; image=$2; shift 2 ;;
    --skip-build) check_build=0; shift ;;
    --*) usage ;;
    *) configs+=("$1"); shift ;;
  esac
done
if (( ! ${#configs[@]} )); then
  for config in comparators/configs/*.json; do
    configs+=("$(basename "$config" .json)")
  done
fi
for config in "${configs[@]}"; do
  [[ "$config" =~ ^[A-Za-z0-9_-]+$ && -f "comparators/configs/$config.json" ]] || usage
done

bundle=$(realpath "$(lean --print-prefix)")
lean_version=$("$bundle/bin/lean" --version)
[[ "$lean_version" == *"version 4.35.0,"* &&
   "$lean_version" == *"eb6cafb7290e8bd5f2937522d8d804f58f02bafc"* ]] || {
  echo "Select the pinned Lean 4.35.0 toolchain before running this script." >&2
  exit 2
}
packages=$(realpath .lake/packages)
cpu_set=$(python3 -c 'import os; print(",".join(str(x) for x in sorted(os.sched_getaffinity(0))[:2]))')
limit=${COMPARATOR_TIMEOUT:-45m}
export LEAN_NUM_THREADS=2
export GIT_OPTIONAL_LOCKS=0
unset COMPARATOR_BWRAP
export PATH="$bundle/bin:$PATH"

check_pins() {
  python3 verification/check.py --dependency-checkouts
}

check_pins > "$logs/dependencies.tsv"
{
  printf '%s\n' "$lean_version"
  printf 'Project HEAD\t%s\n' "$(python3 -c 'import json;print(json.load(open("verification/source.json"))["mathematical_source_sha256"])')"
  printf 'Linux\t%s\n' "$(uname -srm)"
  printf 'CPU affinity\t%s\n' "$cpu_set"
  printf 'Per-command timeout\t%s\n' "$limit"
  if [[ -n "$image" ]]; then
    printf 'Container image\t%s\n' "$(docker image inspect "$image" --format '{{.Id}}')"
  fi
} > "$logs/setup.txt"

run() {
  if [[ -n "$image" ]]; then
    # The Docker profiles otherwise block nested bwrap's namespaces and proc mount.
    # Lake's bwrap stays enabled. No host network, extra capabilities, or credentials
    # are mounted. Dependencies and the toolchain are mounted read-only.
    timeout --kill-after=20s "$limit" docker run --rm --network none \
      --user "$(id -u):$(id -g)" --cap-drop ALL \
      --security-opt no-new-privileges \
      --security-opt seccomp=unconfined --security-opt systempaths=unconfined \
      --mount "type=bind,src=$project,dst=$project" \
      --mount "type=bind,src=$packages,dst=$packages,readonly" \
      --mount "type=bind,src=$bundle,dst=$bundle,readonly" \
      -e "PATH=$bundle/bin:/usr/bin:/bin" -e LEAN_NUM_THREADS=2 \
      -w "$project" "$image" taskset -c "$cpu_set" "$@"
  else
    timeout --kill-after=20s "$limit" taskset -c "$cpu_set" "$@"
  fi
}

printf 'check\texit\n' > "$logs/status.tsv"
result=0
check() {
  local label=$1
  shift
  local status=0
  {
    printf 'Command:'
    printf ' %q' "$@"
    printf '\n'
    run "$@"
  } > "$logs/$label.log" 2>&1 || status=$?
  printf '%s\t%d\n' "$label" "$status" >> "$logs/status.tsv"
  printf '%s: %d\n' "$label" "$status"
  if (( status != 0 )); then result=1; fi
}

if (( check_build )); then
  check production-build lake --no-cache --no-ansi --fail-fast build
fi
for config in "${configs[@]}"; do
  check "$config" lake comparator --config "comparators/configs/$config.json"
done
check_pins > "$logs/dependencies-after.tsv"
cmp "$logs/dependencies.tsv" "$logs/dependencies-after.tsv"
exit "$result"

#!/usr/bin/env bash
# Run alternative checks when a full Comparator replay hits the workspace limit.
# Requires the pair to have been built in the isolated project.
set -euo pipefail
if [[ $# != 3 ]]; then
  echo "Usage: $0 LOG_DIRECTORY DOCKER_IMAGE CONFIG_NAME" >&2
  exit 2
fi
mkdir -p "$1"
logs=$(realpath "$1")
image=$2
config=$3
[[ "$config" =~ ^[A-Za-z0-9_-]+$ ]] || exit 2
project=$(pwd -P)
spec="$project/comparators/configs/$config.json"
[[ -f "$spec" ]] || exit 2
bundle=$(realpath "$(lean --print-prefix)")
version=$("$bundle/bin/lean" --version)
[[ "$version" == *"eb6cafb7290e8bd5f2937522d8d804f58f02bafc"* ]] || exit 2
packages=$(realpath .lake/packages)
sha256sum verification/source.json > "$logs/source-record.sha256"
printf 'check\texit\n' > "$logs/status.tsv"
python3 - "$spec" "$logs/config.json" <<'PYCFG'
import json,sys
with open(sys.argv[1]) as source:
    config = json.load(source)
config["external_kernels"] = {
    "con-ron": ["con-ron", "--verified", "--jobs=1", "--progress=5000"]
}
with open(sys.argv[2], "w") as output:
    json.dump(config, output, indent=2)
    output.write("\n")
PYCFG
cat /sys/fs/cgroup/memory.events > "$logs/memory-events-start.txt"
trap 'cat /sys/fs/cgroup/memory.events > "$logs/memory-events-end.txt"' EXIT
cpu_set=$(python3 -c 'import os; print(",".join(str(x) for x in sorted(os.sched_getaffinity(0))[:2]))')
limit=${COMPARATOR_TIMEOUT:-45m}

# Exact target list used by Lean 4.35.0's Lake.Check.compareIt, in the
# no-definition-hole case.
python3 - "$spec" > "$logs/targets.txt" <<'PY'
import json
import sys
c = json.load(open(sys.argv[1]))
assert not c.get("definition_names")
if "Quot.sound" in c["permitted_axioms"]:
    print("Quot\nQuot.mk\nQuot.lift\nQuot.ind")
for name in c["theorem_names"] + c["permitted_axioms"]:
    print(name)
print("""Nat.add
Nat.sub
Nat.mul
Nat.pow
Nat.gcd
Nat.div
Nat.mod
Nat.beq
Nat.ble
Nat.land
Nat.lor
Nat.xor
Nat.shiftLeft
Nat.shiftRight
String.ofList
Char.ofNat
List
eagerReduce
Nat
String
String.mk
Char
optParam
autoParam
semiOutParam
outParam""")
PY
mapfile -t targets < "$logs/targets.txt"
for kind in challenge solution; do
  mod=$(python3 -c 'import sys,json;print(json.load(open(sys.argv[1]))[sys.argv[2]+"_module"])' "$spec" "$kind")
  printf '%s\t%s\n' "$kind" "$mod"
done > "$logs/modules.tsv"

container() {
  timeout --kill-after=20s "$limit" docker run --rm --network none \
    --user "$(id -u):$(id -g)" --cap-drop ALL --security-opt no-new-privileges \
    --security-opt seccomp=unconfined --security-opt systempaths=unconfined \
    --mount "type=bind,src=$project,dst=$project,readonly" \
    --mount "type=bind,src=$packages,dst=$packages,readonly" \
    --mount "type=bind,src=$bundle,dst=$bundle,readonly" \
    --mount "type=bind,src=$logs,dst=$logs,readonly" \
    -e "PATH=$bundle/bin:/usr/bin:/bin" -e MIMALLOC_PURGE_DELAY=0 \
    -w "$project" "$image" taskset -c "$cpu_set" "$@"
}

# Bind the output file to the module, command, and exact compiled inputs
# before testing it. Read-only code mounts and an empty network remain in use.
while IFS=$'\t' read -r kind mod; do
  export_status=0
  printf 'Command: Bubblewrap leanexport %q -- [targets.txt]\n' "$mod" > "$logs/$kind-export.log"
  container bash -c '
    lean_path=$(lake env printenv LEAN_PATH)
    exec bwrap --ro-bind / / --tmpfs /tmp --tmpfs /root --tmpfs /home \
      --proc /proc --dev /dev --unshare-all --new-session --die-with-parent \
      --clearenv --setenv PATH "$PATH" --setenv LEAN_PATH "$lean_path" \
      --setenv LEAN_ABORT_ON_PANIC 1 -- leanexport "$@"
  ' exporter "$mod" -- "${targets[@]}" > "$logs/$kind.ndjson" 2>> "$logs/$kind-export.log" ||
    export_status=$?
  printf '%s-export\t%d\n' "$kind" "$export_status" >> "$logs/status.tsv"
  if [[ "$export_status" != 0 ]]; then
    exit "$export_status"
  fi
done < "$logs/modules.tsv"

(cd "$logs" && sha256sum challenge.ndjson solution.ndjson) > "$logs/exports.sha256"
check() {
  local label=$1
  shift
  local exit_code=0
  {
    printf 'Command:'
    printf ' %q' "$@"
    printf '\n'
    container "$@"
  } > "$logs/$label.log" 2>&1 || exit_code=$?
  printf '%s\t%d\n' "$label" "$exit_code" >> "$logs/status.tsv"
}

if [[ "${RECOVERY_INTEGRATED:-0}" == 1 ]]; then
  # The official combined check still includes the default Lean replay.
  check comparator lake comparator --config "$logs/config.json" \
    --challenge-from-export "$logs/challenge.ndjson" --solution-from-export "$logs/solution.ndjson"
  if rg -q '^comparator[[:space:]]+0$' "$logs/status.tsv"; then
    exit 0
  fi
else
  # Rerun the pinned Lake statement and axiom stages on the retained exports,
  # releasing their memory before the independent kernel starts.
  cp "$(dirname "$0")/../comparators/CompareExport.lean" "$logs/CompareExport.lean"
  compare_arguments=("$logs/config.json" "$logs/challenge.ndjson" "$logs/solution.ndjson")
  if [[ "${RECOVERY_INTERPRETED_COMPARE:-0}" == 1 ]]; then
    check export-compare lean --run "$logs/CompareExport.lean" "${compare_arguments[@]}"
  else
    # Compile the trusted driver before exposing it to the exports.
    # The comparison itself runs in the read-only container.
    compile_status=0
    (
      cd "$logs"
      set -x
      "$bundle/bin/lean" -c CompareExport.c CompareExport.lean &&
        "$bundle/bin/leanc" -o CompareExport CompareExport.c \
          -L"$bundle/lib/lean" -lLake_shared -Wl,-rpath,"$bundle/lib/lean"
    ) > "$logs/compile-driver.log" 2>&1 || compile_status=$?
    printf 'compile-driver\t%d\n' "$compile_status" >> "$logs/status.tsv"
    if [[ "$compile_status" != 0 ]]; then
      exit "$compile_status"
    fi
    check export-compare "$logs/CompareExport" "${compare_arguments[@]}"
  fi
  if ! rg -q '^export-compare[[:space:]]+0$' "$logs/status.tsv"; then
    exit 1
  fi
  check con-ron con-ron --verified --jobs=1 --progress=5000 "$logs/solution.ndjson"
fi
# Retry the identical export without Lake's resident parse allocations.
if [[ "${RECOVERY_NATIVE_STANDALONE:-0}" == 1 ]]; then
  check standalone-native leanchecker --from-export "$logs/solution.ndjson"
fi
solution_module=$(awk -F '\t' '$1=="solution" { print $2 }' "$logs/modules.tsv")
check compiled-imports-replay lake env leanchecker --verbose "$solution_module"
# A separate replay does not make the integrated Comparator run pass.
exit 1

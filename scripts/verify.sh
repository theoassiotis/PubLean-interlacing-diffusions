#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
python3 verification/check.py
[[ $(lean --version) == *"commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc,"* ]]
mkdir -p .lake/release-verification
logs=$(mktemp -d .lake/release-verification/run.XXXXXX)
run() {
  local name=$1 status=0
  shift
  printf '%q ' "$@" > "$logs/$name.command"
  printf '\n' >> "$logs/$name.command"
  "$@" > "$logs/$name.log" 2>&1 || status=$?
  printf '%s\t%s\n' "$name" "$status" | tee -a "$logs/status.tsv"
  tail -n 10 "$logs/$name.log"
  return "$status"
}
printf 'Evidence directory %s\n' "$logs"
run build lake build
mapfile -t modules < <(python3 -c 'import json;print("\n".join(sorted({s["solution_module"] for s in json.load(open("verification/statements.json"))["statements"]})))')
run dependency-pins python3 verification/check.py --dependency-checkouts
run solutions lake build "${modules[@]}"
run statements-and-axioms lake env lean verification/Check.lean
run axiom-policy python3 verification/check.py --axiom-log "$logs/statements-and-axioms.log"

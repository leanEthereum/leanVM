#!/usr/bin/env bash
# Validate the linked x86-64 verifier on Linux, from a native aggregate decode to a Lean Host.
# Usage: run/empirical-check.sh [--bindings DIR] [--elf FILE]
# DIR supplies the native build and aggregate-smoke.py. CHECK_VM_FIXTURES is forwarded to check.sh.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
project=$(dirname "$here")
formal=$(cd "$project/../.." && pwd)
repo=$(dirname "$formal")
bindings=$repo/bindings
elf=
while [[ $# -gt 0 ]]; do
  case $1 in
    --bindings) bindings=${2:?missing bindings directory}; shift 2 ;;
    --elf) elf=${2:?missing ELF path}; shift 2 ;;
    *) echo "usage: $0 [--bindings DIR] [--elf FILE]" >&2; exit 2 ;;
  esac
done
[[ $(uname -s) == Linux && $(uname -m) == x86_64 ]] || {
  echo "the live VM empirical check needs x86-64 Linux" >&2; exit 2;
}
bindings=$(realpath "$bindings")
sig_run=$formal/Proofs/lean_sig_asm/run
checker=$project/.lake/build/bin/check-linked-elf-vm-x64
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEANVM_TIER=${LEANVM_TIER:-base}
export RAYON_NUM_THREADS=${RAYON_NUM_THREADS:-2}

CHECK_OUT="$tmp/fixtures-run" "$here/check.sh"
(cd "$formal" && python3 -I lake-build.py --jobs 2 Proofs/lean_vm_asm \
  check-linked-elf-vm-x64 Bridge.VmAsm.Statement.Arm VmAsm.Witness.X64.Linear)
if [[ -z $elf ]]; then
  (cd "$bindings" && cargo build --release -p lean-pq-native)
  elf=$bindings/target/release/liblean_pq_native.so
fi
elf=$(realpath "$elf")
caller=("$(command -v python3)" "$bindings/native/scripts/aggregate-smoke.py" "$elf")

"$checker" "$elf"
"$sig_run/assert-proved-entry.sh" --vm --checker "$checker" "$elf" -- "${caller[@]}"
python3 "$here/check-stack-budget.py" --bindings "$bindings" --json "$tmp/budgets.json"
python3 "$here/capture_live_snapshot.py" --checker "$checker" --elf "$elf" --out "$tmp/live.json" \
  --budgets "$tmp/budgets.json" -- "${caller[@]}"
python3 "$here/elf_witness.py" --snapshot "$tmp/live.json" --out "$tmp/Live.lean"
(cd "$project" && lake env lean -j1 -s 32768 -DwarningAsError=true "$tmp/Live.lean")
"$here/test-gates-mutation.sh"
echo "VM EMPIRICAL CHECKS PASSED"

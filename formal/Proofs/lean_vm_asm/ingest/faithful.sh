#!/usr/bin/env bash
# Kraken's printers (`print-rustc-code-vm-arm` and `print-rustc-code-vm-x64`) print the program
# elaborated from committed assembly, `Vm.code`, for NativeRustcVmArm and
# NativeRustcVmX64. This script assembles each printed program, and assembles rustc's assembly
# (`formal/Bridge/rustc_vm/vm/asm/vm-{aarch64,x86_64}.s`, which `rustc_vm/build.sh` builds when missing) the same way.
# compare.py then checks that every core function has the same bytes and relocations in both, and that the data
# the functions refer to is the same (its docstring says how relocations and data are compared, and the one
# encoding it allows to differ). The panic entries, traps in the ingested programs, are not compared.
# The x86-64 comparison restores layout-only alignments and checks that they emit no bytes.
# Reachability and parsing are checked, not trusted: the comparison trusts Kraken's printers, the assembler and
# compare.py.
#
# Usage, from anywhere: ingest/faithful.sh [--assembly-dir DIR]
# The override compares alternate rustc .s inputs against the same ingested programs and checks.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
native=$(cd "$here/.." && pwd)
bridge=$(cd "$native/../../Bridge" && pwd)
if [[ $# -eq 0 ]]; then
  out=$bridge/rustc_vm/vm/asm
  for asm in "$out"/vm-{aarch64,x86_64}.s; do
    [[ -f $asm ]] || { "$bridge/rustc_vm/build.sh" >&2; break; }
  done
elif [[ $# -eq 2 && $1 == --assembly-dir ]]; then
  out=$2
  for asm in "$out"/vm-{aarch64,x86_64}.s; do
    [[ -f $asm ]] || { echo "missing alternate assembly: $asm" >&2; exit 2; }
  done
else
  echo "usage: $0 [--assembly-dir DIR]" >&2
  exit 2
fi

python3 -I "$native/../../lake-build.py" --jobs 2 "$native" print-rustc-code-vm-arm print-rustc-code-vm-x64 >&2
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
status=0
empty_aligns="$bridge/rustc_vm/ingest/vm-x86_64-empty-aligns.txt"
empty_tool="$here/empty-aligns.py"
for arch in arm x64; do
  case $arch in
    arm) target=aarch64-unknown-linux-musl rustc=$out/vm-aarch64.s ;;
    x64) target=x86_64-unknown-linux-musl rustc=$out/vm-x86_64.s ;;
  esac
  "$native/.lake/build/bin/print-rustc-code-vm-$arch" "$tmp/vm-$arch-ingested.s"
  if [ "$arch" = x64 ]; then
    python3 -B "$empty_tool" find "$rustc" | diff -u "$empty_aligns" -
    python3 -B "$empty_tool" restore "$rustc" "$bridge/rustc_vm/ingest/vm-names.txt" "$empty_aligns" \
      "$tmp/vm-x64-ingested.s" >"$tmp/vm-x64-restored.s"
    clang --target=$target -Wa,-L -c "$tmp/vm-x64-restored.s" -o "$tmp/vm-x64-ingested.o"
    python3 -B "$empty_tool" check "$empty_aligns" "$tmp/vm-x64-ingested.o"
  else
    clang --target=$target -c "$tmp/vm-arm-ingested.s" -o "$tmp/vm-arm-ingested.o"
  fi
  clang --target=$target -c "$rustc" -o "$tmp/vm-$arch-rustc.o"
  python3 "$here/compare.py" --entry leanvm_verify "$tmp/vm-$arch-rustc.o" "$tmp/vm-$arch-ingested.o" || status=1
done
exit $status

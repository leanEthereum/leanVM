#!/usr/bin/env bash
# Kraken's printers (`print-rustc-code-vm-arm` and `print-rustc-code-vm-x64`, which add only section and alignment
# directives) print the program elaborated from committed assembly, `Vm.code`, for NativeRustcVmArm and
# NativeRustcVmX64. This script assembles each printed program, and assembles rustc's assembly
# (rustc/vm/asm/vm-{aarch64,x86_64}.s, which rustc/build.sh builds when missing) the same way.
# compare.py then checks that every core function has the same bytes and relocations in both, and that the data
# the functions refer to is the same (its docstring says how relocations and data are compared, and the one
# encoding it allows to differ). The panic entries, traps in the ingested programs, are not compared.
# Reachability and parsing are checked, not trusted: the comparison trusts Kraken's printers, the assembler and
# compare.py.
#
# Usage, from anywhere: rustc/ingest/faithful.sh
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
native=$(cd "$here/../.." && pwd)
out=$native/rustc/vm/asm

for asm in "$out"/vm-{aarch64,x86_64}.s; do
  [ -f "$asm" ] || { "$native/rustc/build.sh" >&2; break; }
done

(cd "$native" && lake build -q print-rustc-code-vm-arm print-rustc-code-vm-x64 >&2)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
status=0
for arch in arm x64; do
  case $arch in
    arm) target=aarch64-unknown-none-softfloat rustc=$out/vm-aarch64.s ;;
    x64) target=x86_64-unknown-none rustc=$out/vm-x86_64.s ;;
  esac
  "$native/.lake/build/bin/print-rustc-code-vm-$arch" "$tmp/vm-$arch-ingested.s"
  clang --target=$target -c "$tmp/vm-$arch-ingested.s" -o "$tmp/vm-$arch-ingested.o"
  clang --target=$target -c "$rustc" -o "$tmp/vm-$arch-rustc.o"
  python3 "$here/compare.py" --entry leanvm_verify "$tmp/vm-$arch-rustc.o" "$tmp/vm-$arch-ingested.o" || status=1
done
exit $status

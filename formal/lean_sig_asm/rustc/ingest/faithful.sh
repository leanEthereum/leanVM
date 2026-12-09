#!/usr/bin/env bash
# The program elaborated from committed assembly is rustc's: the shared functions' program
# (NativeRustcArm.Common.code, NativeRustcX64.Common.code), printed by Kraken's printer (`print-rustc-code-arm`
# and `print-rustc-code-x64`, which add only section and alignment directives) and assembled, has the bytes and
# relocations of rustc's assembly (rustc/asm/signatures-aarch64.s, rustc/asm/signatures-x86_64.s; rustc/build.sh
# builds them when missing) assembled the same way, in each of the five shared functions, and the data they refer
# to (compare.py says how relocations and data are compared, and the one encoding it allows to differ). The panic
# entries, traps in the ingested program, are not compared. Reachability and parsing are checked, not trusted:
# the comparison trusts Kraken's printers, the assembler and compare.py.
#
# Usage, from anywhere: rustc/ingest/faithful.sh
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
native=$(cd "$here/../.." && pwd)
out=$native/rustc/asm

for asm in "$out"/signatures-{aarch64,x86_64}.s; do
  [ -f "$asm" ] || { "$native/rustc/build.sh" >&2; break; }
done

(cd "$native" && lake build -q print-rustc-code-arm print-rustc-code-x64 >&2)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
status=0
for arch in arm x64; do
  case $arch in
    arm) target=aarch64-unknown-linux-musl rustc=$out/signatures-aarch64.s ;;
    x64) target=x86_64-unknown-linux-musl rustc=$out/signatures-x86_64.s ;;
  esac
  printer=$native/.lake/build/bin/print-rustc-code-$arch
  "$printer" common "$tmp/common-$arch-ingested.s"
  mapfile -t entries < <("$printer" common-entries)
  if [ "${#entries[@]}" -ne 5 ]; then
    echo "error: print-rustc-code-$arch common-entries: ${#entries[@]} entries, not 5" >&2
    exit 1
  fi
  clang --target=$target -c "$tmp/common-$arch-ingested.s" -o "$tmp/common-$arch-ingested.o"
  clang --target=$target -c "$rustc" -o "$tmp/common-$arch-rustc.o"
  args=()
  for entry in "${entries[@]}"; do args+=(--entry "$entry"); done
  python3 "$here/compare.py" "${args[@]}" "$tmp/common-$arch-rustc.o" "$tmp/common-$arch-ingested.o" || status=1
done
exit $status

#!/usr/bin/env bash
# The programs elaborated from committed assembly are rustc's: each program (`common`, the five shared functions'
# `Common.code`; `sphincs`, the `Sphincs.code` of
# NativeRustcArm and NativeRustcX64, and `wrapper_bool` and `wrapper_checked`, their `Wrapper.Bool.code` and
# `Wrapper.Checked.code`), printed by Kraken's printer (`print-rustc-code-arm` and `print-rustc-code-x64`, which add
# only section and alignment directives) and assembled, has the bytes and relocations of rustc's assembly
# (rustc/asm/signatures-{aarch64,x86_64}.s and rustc/asm/wrapper-{aarch64,x86_64}.s; rustc/build.sh builds them when
# missing)
# assembled the same way, in every core function, and the data they refer to (compare.py says how relocations and
# data are compared, and the one encoding it allows to differ). The panic entries, traps in the ingested programs,
# are not compared. Reachability and parsing are checked, not trusted: the comparison trusts Kraken's printers,
# the assembler and compare.py.
#
# Usage, from anywhere: rustc/ingest/faithful.sh
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
native=$(cd "$here/../.." && pwd)
out=$native/rustc/asm

for asm in "$out"/signatures-{aarch64,x86_64}.s "$out"/wrapper-{aarch64,x86_64}.s; do
  [ -f "$asm" ] || { "$native/rustc/build.sh" >&2; break; }
done

(cd "$native" && lake build -q print-rustc-code-arm print-rustc-code-x64 >&2)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
status=0
for spec in "sphincs:sphincs_verify:signatures:" "wrapper_bool:sphincs_verify_bool:wrapper:--allow-extern=sphincs_verify" "wrapper_checked:sphincs_verify_checked:wrapper:--allow-extern=sphincs_verify" "common::signatures:"; do
  IFS=: read -r mode entry prefix extra <<<"$spec"
  for arch in arm x64; do
    case $arch in
      arm) target=aarch64-unknown-linux-musl rustc=$out/${prefix}-aarch64.s ;;
      x64) target=x86_64-unknown-linux-musl rustc=$out/${prefix}-x86_64.s ;;
    esac
    printer=$native/.lake/build/bin/print-rustc-code-$arch
    "$printer" "$mode" "$tmp/$mode-$arch-ingested.s"
    entries=(--entry "$entry")
    if [ "$mode" = common ]; then
      mapfile -t names < <("$printer" common-entries)
      if [ "${#names[@]}" -ne 5 ]; then
        echo "error: print-rustc-code-$arch common-entries: ${#names[@]} entries, not 5" >&2
        exit 1
      fi
      entries=()
      for name in "${names[@]}"; do entries+=(--entry "$name"); done
    fi
    clang --target=$target -c "$tmp/$mode-$arch-ingested.s" -o "$tmp/$mode-$arch-ingested.o"
    clang --target=$target -c "$rustc" -o "$tmp/$mode-$arch-rustc.o"
    # shellcheck disable=SC2086
    python3 "$here/compare.py" "${entries[@]}" $extra "$tmp/$mode-$arch-rustc.o" "$tmp/$mode-$arch-ingested.o" || status=1
  done
done
exit $status

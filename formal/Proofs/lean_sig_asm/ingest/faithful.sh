#!/usr/bin/env bash
# Kraken's printers (`print-rustc-code-arm` and `print-rustc-code-x64`, which add only section and alignment
# directives) print each program elaborated from committed assembly, for NativeRustcArm and NativeRustcX64:
# `common`, the six shared functions' `Common.code`; `xmss`, the `Xmss.code`; `sphincs`, the `Sphincs.code`;
# `wrapper_bool` and `wrapper_checked`, the `Wrapper.Bool.code` and `Wrapper.Checked.code`; `xmss_wrapper_bool` and
# `xmss_wrapper_checked`, the `Wrapper.XmssBool.code` and `Wrapper.XmssChecked.code`. This script assembles each printed
# program, and assembles rustc's assembly (`formal/Bridge/rustc/asm/signatures-{aarch64,x86_64}.s`,
# `wrapper-{aarch64,x86_64}.s` and `xmss-wrapper-{aarch64,x86_64}.s`, which `formal/Bridge/rustc/build.sh` builds when missing) the same way.
# compare.py then checks that every core function has the same bytes and relocations in both, and that the data
# the functions refer to is the same (its docstring says how relocations and data are compared, and the one
# encoding it allows to differ). The panic entries, traps in the ingested programs, are not compared.
# Reachability and parsing are checked, not trusted: the comparison trusts Kraken's printers, the assembler and
# compare.py.
#
# Usage, from anywhere: ingest/faithful.sh
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
native=$(cd "$here/.." && pwd)
bridge=$(cd "$native/../../Bridge" && pwd)
out=$bridge/rustc/asm

for asm in "$out"/signatures-{aarch64,x86_64}.s "$out"/wrapper-{aarch64,x86_64}.s "$out"/xmss-wrapper-{aarch64,x86_64}.s; do
  [ -f "$asm" ] || { "$bridge/rustc/build.sh" >&2; break; }
done

(cd "$native" && lake build -q print-rustc-code-arm print-rustc-code-x64 >&2)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
status=0
for spec in "xmss:xmss_verify:signatures:" "sphincs:sphincs_verify:signatures:" "wrapper_bool:sphincs_verify_bool:wrapper:--allow-extern=sphincs_verify" "wrapper_checked:sphincs_verify_checked:wrapper:--allow-extern=sphincs_verify" "xmss_wrapper_bool:xmss_verify_bool:xmss-wrapper:--allow-extern=xmss_verify" "xmss_wrapper_checked:xmss_verify_checked:xmss-wrapper:--allow-extern=xmss_verify" "common::signatures:"; do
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
      if [ "${#names[@]}" -ne 6 ]; then
        echo "error: print-rustc-code-$arch common-entries: ${#names[@]} entries, not 6" >&2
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

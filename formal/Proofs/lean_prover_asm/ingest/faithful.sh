#!/usr/bin/env bash
# Kraken's printers (`print-transcript-code-arm` and `print-transcript-code-x64`, which add only section directives)
# print each program elaborated from committed assembly, for NativeRustcProverArm and NativeRustcProverX64: `new`,
# `observe`, `sample` and `absorb_nonce`, the `Transcript.{New,Observe,Sample,AbsorbNonce}.code`. This script
# assembles each printed program, and assembles rustc's assembly
# (`formal/Bridge/rustc/asm/transcript-{aarch64,x86_64}.s`, which `formal/Bridge/rustc/build-transcript.sh` builds
# when missing) the same way. compare.py then checks that the entry point has the same bytes and relocations in
# both, by `Proofs/lean_sig_asm`'s compare.py (whose docstring says how relocations are compared,
# and the one encoding it allows to differ). What an entry point refers to and its program does not hold is compared
# as compare.py's docstring says: a callee by name, which must be a label the printer's `callees` gives (the
# `keccak_f`, `memcpy` and `memset` `formal/Bridge` ingests for the signatures, whose instructions shared.sh compares
# with this assembly's) or a panic entry, a trap in the theorems; the data a panic passes, by the relocations against it.
# The assembly must be the one `SHA256SUMS-transcript` pins: a changed file fails before anything is built. Parsing is
# checked, not trusted: the comparison trusts Kraken's printers, the assembler and the two compare.py.
#
# Usage, from anywhere: ingest/faithful.sh
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
package=$(cd "$here/.." && pwd)
bridge=$(cd "$package/../../Bridge" && pwd)
out=$bridge/rustc/asm

for asm in "$out"/transcript-{aarch64,x86_64}.s; do
  [ -f "$asm" ] || { "$bridge/rustc/build-transcript.sh" >&2; break; }
done

# Both sides are read from the assembly, so it must be the one SHA256SUMS-transcript pins.
(cd "$bridge/rustc" && sha256sum -c --quiet SHA256SUMS-transcript >&2)

(cd "$package" && lake build -q print-transcript-code-arm print-transcript-code-x64 >&2)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
status=0
for arch in arm x64; do
  case $arch in
    arm) target=aarch64-unknown-linux-musl rustc=$out/transcript-aarch64.s ;;
    x64) target=x86_64-unknown-linux-musl rustc=$out/transcript-x86_64.s ;;
  esac
  printer=$package/.lake/build/bin/print-transcript-code-$arch
  mapfile -t names < <("$printer" callees)
  if [ "${#names[@]}" -ne 3 ]; then
    echo "error: print-transcript-code-$arch callees: ${#names[@]} labels, not 3" >&2
    exit 1
  fi
  externs=()
  for name in "${names[@]}"; do externs+=("--allow-extern=$name"); done
  clang --target=$target -c "$rustc" -o "$tmp/$arch-rustc.o"
  for mode in new observe sample absorb_nonce; do
    "$printer" "$mode" "$tmp/$mode-$arch-ingested.s"
    python3 -I "$here/compare.py" --data "$rustc" "$tmp/$mode-$arch-ingested.s" >"$tmp/$mode-$arch-data.s"
    cat "$tmp/$mode-$arch-data.s" >>"$tmp/$mode-$arch-ingested.s"
    clang --target=$target -c "$tmp/$mode-$arch-ingested.s" -o "$tmp/$mode-$arch-ingested.o"
    python3 -I "$here/compare.py" "--entry=transcript_$mode" "${externs[@]}" "$tmp/$arch-rustc.o" \
      "$tmp/$mode-$arch-ingested.o" || status=1
  done
done
exit $status

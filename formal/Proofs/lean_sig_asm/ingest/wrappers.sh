#!/usr/bin/env bash
# Regenerate the small committed module wrappers from assembly and RustcIngest.Core's import graph,
# and the `.rodata` table and dead-label names in NativeRustc{Arm,X64}/Rodata/Names.lean, and derive
# `rustc/asm/*.aligns`, the alignment directives that pad zero bytes: all in `formal/Bridge`.
# Usage, from anywhere: ingest/wrappers.sh [--check]
set -euo pipefail

case ${1:-} in
  "" | --check) ;;
  *) echo "usage: $0 [--check]" >&2; exit 2 ;;
esac

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
native=$(cd "$here/.." && pwd)
bridge=$(cd "$native/../../Bridge" && pwd)
generated=$(mktemp -d)
trap 'rm -rf "$generated"' EXIT

# The alignment directives inside functions that pad zero bytes, which the ingestion drops
# (`Arch.zeroAligns`): derived by assembling the committed assembly (needs `clang`, `llvm-objdump`
# and `llvm-readelf`), and read by the ingestion from `rustc/asm/*.aligns`.
status=0
for stem in signatures wrapper xmss-wrapper; do
  for target in x86_64 aarch64; do
    file=$bridge/rustc/asm/$stem-$target.aligns
    python3 "$here/zero_aligns.py" "$bridge/rustc/asm/$stem-$target.s" "$target" >"$generated/$stem-$target.aligns"
    if [ "${1:-}" = --check ]; then
      diff "$generated/$stem-$target.aligns" "$file" || status=1
    else
      cp "$generated/$stem-$target.aligns" "$file"
    fi
  done
done
(cd "$native" && lake build -q Bridge.RustcIngest.Arm Bridge.RustcIngest.X64 RustcIngest.Generate)
# The generators read `rustc/asm` from the working directory: Bridge's.
(
  cd "$bridge"
  lake --dir "$native" env lean --run "$native/cli/GenerateRustcWrappersArm.lean" "$generated"
  lake --dir "$native" env lean --run "$native/cli/GenerateRustcWrappersX64.lean" "$generated"
)

for ns in NativeRustcArm NativeRustcX64; do
  if [ "${1:-}" = --check ]; then
    diff "$generated/$ns/Rodata/Names.lean" "$bridge/$ns/Rodata/Names.lean" || status=1
    if [ -f "$bridge/$ns/Code/Xmss.lean" ]; then
      diff -r "$generated/$ns/Code" "$bridge/$ns/Code" || status=1
      diff "$generated/$ns/Code.lean" "$bridge/$ns/Code.lean" || status=1
    else
      diff -r -x Xmss -x Xmss.lean -x XmssAlign.lean "$generated/$ns/Code" "$bridge/$ns/Code" || status=1
      diff <(grep -v '\.Code\.Xmss\.' "$generated/$ns/Code.lean") "$bridge/$ns/Code.lean" || status=1
    fi
  else
    while IFS= read -r -d '' file; do
      if grep -Eq '^ingest_(arm|x64) ' "$file" && [ ! -f "$generated/${file#"$bridge/"}" ]; then
        rm "$file"
      fi
    done < <(find "$bridge/$ns/Code" -name '*.lean' -print0)
    find "$bridge/$ns/Code" -mindepth 1 -type d -empty -delete
    cp -R "$generated/$ns/Code/." "$bridge/$ns/Code/"
    cp "$generated/$ns/Code.lean" "$bridge/$ns/Code.lean"
    cp "$generated/$ns/Rodata/Names.lean" "$bridge/$ns/Rodata/Names.lean"
  fi
done
if [ "$status" -eq 0 ]; then echo "ingestion wrappers up to date"; fi
exit "$status"

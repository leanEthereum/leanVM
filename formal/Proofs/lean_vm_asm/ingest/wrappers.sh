#!/usr/bin/env bash
# Regenerate the small committed module wrappers from assembly and RustcIngest.Core's import graph,
# the `.rodata` table and dead-label names in NativeRustcVm{Arm,X64}/Rodata/Names.lean, and derive
# `rustc_vm/ingest/vm-x86_64.aligns`, the alignment directives that pad zero bytes: all in `formal/Bridge`.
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
# and `llvm-readelf`), and read by the ingestion from `rustc_vm/ingest/vm-x86_64.aligns`. The AArch64
# assembly has no alignment directive inside a function, and its ingestion reads no table.
aligns=vm-x86_64.aligns
python3 -B "$native/../lean_sig_asm/ingest/zero_aligns.py" "$bridge/rustc_vm/vm/asm/vm-x86_64.s" x86_64 \
  Proofs/lean_vm_asm/ingest/wrappers.sh >"$generated/$aligns"
if [ "${1:-}" = --check ]; then
  diff "$generated/$aligns" "$bridge/rustc_vm/ingest/$aligns"
else
  cp "$generated/$aligns" "$bridge/rustc_vm/ingest/$aligns"
fi

python3 -I "$native/../../lake-build.py" --jobs 4 "$native" Bridge.RustcIngest.Arm Bridge.RustcIngest.X64 RustcIngest.Generate
# The generators read `rustc_vm/` from the working directory: Bridge's.
(
  cd "$bridge"
  lake --dir "$native" env lean --run "$native/cli/GenerateRustcWrappersVmArm.lean" "$generated"
  lake --dir "$native" env lean --run "$native/cli/GenerateRustcWrappersVmX64.lean" "$generated"
)

status=0
for ns in NativeRustcVmArm NativeRustcVmX64; do
  if [ "${1:-}" = --check ]; then
    diff "$generated/$ns/Rodata/Names.lean" "$bridge/$ns/Rodata/Names.lean" || status=1
    diff -r "$generated/$ns/Code" "$bridge/$ns/Code" || status=1
    diff "$generated/$ns/Code.lean" "$bridge/$ns/Code.lean" || status=1
  else
    while IFS= read -r -d '' file; do
      if grep -Eq '^ingest_(arm|x64)(_vm)? ' "$file" && [ ! -f "$generated/${file#"$bridge/"}" ]; then
        rm "$file"
      fi
    done < <(find "$bridge/$ns/Code" -name '*.lean' -print0)
    find "$bridge/$ns/Code" -mindepth 1 -type d -empty -delete
    cp -R "$generated/$ns/Code/." "$bridge/$ns/Code/"
    cp "$generated/$ns/Code.lean" "$bridge/$ns/Code.lean"
    mkdir -p "$bridge/$ns/Rodata"
    cp "$generated/$ns/Rodata/Names.lean" "$bridge/$ns/Rodata/Names.lean"
  fi
done
if [ "$status" -eq 0 ]; then echo "ingestion wrappers up to date"; fi
exit "$status"

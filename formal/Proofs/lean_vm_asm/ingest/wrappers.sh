#!/usr/bin/env bash
# Regenerate the small committed module wrappers from assembly and RustcIngest.Core's import graph,
# the `.rodata` table and dead-label names in NativeRustcVm{Arm,X64}/Rodata/Names.lean, and
# `rustc_vm/ingest/vm-x86_64-empty-aligns.txt`: all in `formal/Bridge`.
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
aligns=vm-x86_64-empty-aligns.txt
python3 -B "$here/empty-aligns.py" find "$bridge/rustc_vm/vm/asm/vm-x86_64.s" >"$generated/$aligns"
if [ "${1:-}" = --check ]; then
  diff "$bridge/rustc_vm/ingest/$aligns" "$generated/$aligns"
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

#!/usr/bin/env bash
# Regenerate the small committed module wrappers from assembly and RustcIngest.Core's import graph.
# This branch commits the shared functions and leanXMSS's: the wrappers under NativeRustc{Arm,X64}/Code/Common,
# among them Common/Program, and Code/Xmss, Code/Xmss.lean and Code/XmssAlign.lean.
# NativeRustc{Arm,X64}/Code.lean is written by hand.
# Usage, from anywhere: rustc/ingest/wrappers.sh [--check]
set -euo pipefail

case ${1:-} in
  "" | --check) ;;
  *) echo "usage: $0 [--check]" >&2; exit 2 ;;
esac

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
native=$(cd "$here/../.." && pwd)
generated=$(mktemp -d)
trap 'rm -rf "$generated"' EXIT
(
  cd "$native"
  lake build -q RustcIngest.Arm RustcIngest.X64 RustcIngest.Generate
  lake env lean --run cli/GenerateRustcWrappersArm.lean "$generated"
  lake env lean --run cli/GenerateRustcWrappersX64.lean "$generated"
)

status=0
for ns in NativeRustcArm NativeRustcX64; do
  if [ "${1:-}" = --check ]; then
    for part in Common Xmss Xmss.lean XmssAlign.lean; do
      diff -r "$generated/$ns/Code/$part" "$native/$ns/Code/$part" || status=1
    done
  else
    for part in Common Xmss Xmss.lean XmssAlign.lean; do
      rm -rf "${native:?}/$ns/Code/$part" && cp -R "$generated/$ns/Code/$part" "$native/$ns/Code/"
    done
  fi
done
if [ "$status" -eq 0 ]; then echo "ingestion wrappers up to date"; fi
exit "$status"

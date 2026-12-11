#!/usr/bin/env bash
# Writes the stack table with `lake exe stack-table` and compares its SHA-256 with the pin of the range
# "stack table" in check-image.py's LINKED_RANGES, which check-image.py checks in the stock images. A control
# sets the entry for n = 95 to zero in a copy of the output, and the comparison must reject it.
set -euo pipefail
unset CDPATH

if (($# != 0)); then
    printf 'Usage: %s\n' "$0" >&2
    exit 2
fi

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
lake exe stack-table "$work/stack-table.bin"
python3 -I - replay/check-image.py "$work/stack-table.bin" <<'PYTHON'
import hashlib
from pathlib import Path
import runpy
import struct
import sys

checker, table_path = sys.argv[1:]
(size, digest), = [
    (size, digest) for name, _, size, _, digest in runpy.run_path(checker)["LINKED_RANGES"] if name == "stack table"
]


def matches(table):
    return len(table) == size and hashlib.sha256(table).hexdigest() == digest


table = Path(table_path).read_bytes()
if not matches(table):
    sys.exit("error: the output of lake exe stack-table does not have the pinned digest of the stack table")
changed = bytearray(table)
struct.pack_into("<Q", changed, 8 * 95, 0)
if matches(bytes(changed)):
    sys.exit("error: the stack table comparison accepted the entry for n=95 set to zero")
print(f"The {size} bytes that lake exe stack-table writes have the pinned digest {digest}; the entry for n=95 set"
      " to zero does not.")
PYTHON

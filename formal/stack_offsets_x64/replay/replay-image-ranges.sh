#!/usr/bin/env bash
# Runs `lake exe image-ranges`, which prints the named ranges of `StackOffsetsX64/FileRanges.lean` and the two words
# that `StockSmallCaseRunImage` takes, and writes the bytes that `StockSmallCaseRunImage` takes at the case records and
# the small case data. Compares the printed values with check-image.py's constants (`STUB`, `STUB_OFFSET`,
# `LINKED_RANGES`, `CASE_RECORDS`, `MEMSET_SLOT`, `NEXT`, `RESULT_BSS`, `MEMSET_ENTRY`, `HEAP_START`; every other range
# at file offset `address - 0x400000`, as check-image.py checks it), and the SHA-256 of the written bytes with the pins
# of "case record words" and "small case data" in `LINKED_RANGES` and with `CASE_RECORDS_SHA256`, which check-image.py
# checks in the stock images. Six controls must fail: the stub's offset changed in a copy of the printed lines, the
# initial word of `NEXT` changed there, `memset`'s entry word changed there, `STUB_OFFSET` changed in a copy of
# check-image.py, a byte of word 2 of the first case record changed in a copy of the written bytes, and a byte of the
# small case data changed in a copy of the written bytes.
set -euo pipefail
unset CDPATH

if (($# != 0)); then
    printf 'Usage: %s\n' "$0" >&2
    exit 2
fi

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
lake exe image-ranges "$work" > "$work/ranges.tsv"
python3 -I - replay/check-image.py "$work" <<'PYTHON'
import hashlib
from pathlib import Path
import sys

checker, work = sys.argv[1:]
work = Path(work)


def constants(source):
    namespace = {"__name__": "check_image"}
    exec(compile(source, "check-image.py", "exec"), namespace)
    return namespace


def lean_lines(text):
    """The lines that `lake exe image-ranges` prints, with their numbers as integers."""
    lines = set()
    for line in text.splitlines():
        kind, name, *values = line.split("\t")
        lines.add((kind, name, *(int(value, 0) for value in values)))
    return lines


def expected_lines(c):
    """The same lines, from check-image.py's constants."""
    linked = {name: (start, size) for name, start, size, _, _ in c["LINKED_RANGES"]}

    def at(name, start, size):
        return ("file", name, start, start - 0x400000, size)

    lines = {
        ("file", "stub", c["STUB"][0], c["STUB_OFFSET"], c["STUB"][1] - c["STUB"][0]),
        at("admission", *linked["admission"]),
        at("case records", c["CASE_RECORDS"], 32 * len(c["CASE_ARGUMENTS"])),
        at("small case data", *linked["small case data"]),
        at("stack table", *linked["stack table"]),
        at("memset GOT slot", c["MEMSET_SLOT"], 8),
        at("NEXT", c["NEXT"], 8),
        ("memory", "result and selected_case", c["RESULT_BSS"][0], c["RESULT_BSS"][1] - c["RESULT_BSS"][0]),
        ("word", "memset entry", c["MEMSET_ENTRY"]),
        ("word", "HEAP_START", c["HEAP_START"]),
    }
    return lines, at("case records", *linked["case record words"])


def failures(lean, c, records, small):
    expected, record_words = expected_lines(c)
    found = []
    if record_words not in expected:
        found.append("check-image.py pins the case record words at another range than CASE_RECORDS")
    for line in sorted(lean - expected, key=str):
        found.append(f"lake exe image-ranges prints {line}, which check-image.py does not give")
    for line in sorted(expected - lean, key=str):
        found.append(f"check-image.py gives {line}, which lake exe image-ranges does not print")
    digests = {name: (size, digest) for name, _, size, _, digest in c["LINKED_RANGES"]}
    for name, data in (("case record words", records), ("small case data", small)):
        size, digest = digests[name]
        if len(data) != size or hashlib.sha256(data).hexdigest() != digest:
            found.append(f"the bytes that lake exe image-ranges writes for the {name} do not have the pinned digest")
    pointers = b"".join(records[32 * index : 32 * index + 16] for index in range(len(records) // 32))
    if hashlib.sha256(pointers).hexdigest() != c["CASE_RECORDS_SHA256"]:
        found.append("the first two words of the case records that lake exe image-ranges writes do not have the"
                     " pinned digest")
    return found


source = Path(checker).read_text()
c = constants(source)
lean = lean_lines((work / "ranges.tsv").read_text())
records = (work / "case-records.bin").read_bytes()
small = (work / "small-case-data.bin").read_bytes()
found = failures(lean, c, records, small)
if found:
    sys.exit("error: " + "\nerror: ".join(found))
print(f"The {len(lean)} named ranges and words that lake exe image-ranges prints are check-image.py's, and the"
      " case records and small case data that it writes have the pinned digests.")

stub = next(line for line in lean if line[:2] == ("file", "stub"))
moved = ("file", "stub", stub[2], stub[3] + 1, stub[4])
heap = next(line for line in lean if line[:2] == ("word", "HEAP_START"))
entry = next(line for line in lean if line[:2] == ("word", "memset entry"))
changed_records = bytearray(records)
changed_records[16] ^= 1
changed_small = bytearray(small)
changed_small[16] ^= 1
if source.count("STUB_OFFSET = 0x2F0") != 1:
    sys.exit("error: the control's text STUB_OFFSET = 0x2F0 does not occur once in check-image.py")
controls = (
    ("the stub's file offset printed as 0x2f1", lean - {stub} | {moved}, c, records, small,
     f"lake exe image-ranges prints {moved}, which check-image.py does not give"),
    ("the initial word of NEXT printed as 0x20000008", lean - {heap} | {("word", "HEAP_START", 0x20000008)}, c,
     records, small,
     f"lake exe image-ranges prints {('word', 'HEAP_START', 0x20000008)}, which check-image.py does not give"),
    ("memset's entry word printed as 0x400648", lean - {entry} | {("word", "memset entry", 0x400648)}, c,
     records, small,
     f"lake exe image-ranges prints {('word', 'memset entry', 0x400648)}, which check-image.py does not give"),
    ("STUB_OFFSET = 0x2F1 in check-image.py", lean, constants(source.replace("STUB_OFFSET = 0x2F0",
                                                                             "STUB_OFFSET = 0x2F1")), records, small,
     f"lake exe image-ranges prints {stub}, which check-image.py does not give"),
    ("a byte of the first case record's expected offsets pointer", lean, c, bytes(changed_records), small,
     "the bytes that lake exe image-ranges writes for the case record words do not have the pinned digest"),
    ("a byte of case 1's input word in the small case data", lean, c, records, bytes(changed_small),
     "the bytes that lake exe image-ranges writes for the small case data do not have the pinned digest"),
)
for description, changed_lean, changed_constants, changed_records, changed_small, expected in controls:
    found = failures(changed_lean, changed_constants, changed_records, changed_small)
    if expected not in found:
        sys.exit(f"error: the comparison did not reject {description} as expected: {found}")
    print(f"Rejected {description}: {expected}")
PYTHON

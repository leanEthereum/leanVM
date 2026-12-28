#!/usr/bin/env python3
"""Restore, for assembling, the alignment directives the ingestion drops, and check that they pad nothing.

Usage: restore_aligns.py restore ASM NAMES TABLE PRINTED > RESTORED
       restore_aligns.py check TABLE OBJ

The ingestion drops the alignment directives that `zero_aligns.py`'s TABLE lists (`Arch.zeroAligns`). Such a
directive pads zero bytes in the assembler's final layout, but takes part in its short-branch relaxation, which
can encode the branches around it otherwise. `restore` writes PRINTED, a program Kraken printed, with each listed
directive of ASM back before the label of the block that follows it in ASM, as a layout directive between two
marker labels, not as an instruction of the program. NAMES (`<symbol> <Name>` per line) gives the name of each
function in PRINTED, whose block labels are `.L<Name>_<b>` for ASM's `.LBB<n>_<b>`. `check` fails unless both
markers of every directive TABLE lists are at one place in OBJ, assembled from RESTORED with local labels kept.
"""

import re
import sys
from pathlib import Path

from compare import Elf


def markers(sym, idx):
    return f".Lzero_align_start.{sym}.{idx}", f".Lzero_align_end.{sym}.{idx}"


def read_table(table):
    zeros = {}
    for row in Path(table).read_text().splitlines():
        if not row or row.startswith("#"):
            continue
        sym, _, indices = row.split()
        if indices != "-":
            zeros[sym] = {int(k) for k in indices.split(",")}
    return zeros


def restore(asm, names, table, printed):
    names = dict(row.split() for row in Path(names).read_text().splitlines())
    zeros = read_table(table)
    lines = Path(asm).read_text().splitlines()
    # The function bounds and the order of its `.p2align`s are those of `zero_aligns.py`.
    labels = {}
    fn = None
    for n, raw in enumerate(lines):
        line = raw.strip()
        m = re.fullmatch(r"([A-Za-z_][\w$.]*):", line)
        if m and not m[1].startswith(".L") and n + 1 < len(lines) and lines[n + 1].strip().startswith(".Lfunc_begin"):
            fn, idx = m[1], 0
        elif line.startswith(".Lfunc_end"):
            fn = None
        if fn and re.match(r"\.p2align\b", line):
            if idx in zeros.get(fn, ()):
                block = re.fullmatch(r"\.LBB\d+_(\d+):", lines[n + 1].strip()) if n + 1 < len(lines) else None
                if fn not in names or block is None:
                    raise SystemExit(f"{asm}:{n + 1}: zero-padding alignment of {fn} is not before a named block")
                labels[f".L{names[fn]}_{block[1]}:"] = (fn, idx, line)
            idx += 1
    found = {(fn, idx) for fn, idx, _ in labels.values()}
    missing = [f"{fn} {idx}" for fn, ks in zeros.items() for idx in ks if (fn, idx) not in found]
    if missing:
        raise SystemExit(f"{table}: no such alignment directive in {asm}: {', '.join(missing)}")
    for line in Path(printed).read_text().splitlines(keepends=True):
        site = labels.pop(line.strip(), None)
        if site is not None:
            start, end = markers(*site[:2])
            sys.stdout.write(f"{start}:\n\t{site[2]}\n{end}:\n")
        sys.stdout.write(line)
    if labels:
        raise SystemExit(f"{printed}: missing labels of zero-padding alignments: {', '.join(labels)}")


def check(table, obj):
    where = {s["name"]: (s["shndx"], s["value"]) for s in Elf(obj).syms}
    for fn, ks in read_table(table).items():
        for idx in sorted(ks):
            start, end = markers(fn, idx)
            if start not in where or end not in where:
                raise SystemExit(f"{obj}: alignment {idx} of {fn} is not restored")
            if where[start] != where[end]:
                raise SystemExit(f"{obj}: restored alignment {idx} of {fn} emits bytes")


if __name__ == "__main__":
    {"restore": restore, "check": check}[sys.argv[1]](*sys.argv[2:])

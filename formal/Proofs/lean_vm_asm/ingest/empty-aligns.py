#!/usr/bin/env python3
"""Measure empty in-function x86-64 alignments and restore them for assembly comparison."""

import re
import subprocess
import sys
import tempfile
from pathlib import Path

from compare import Elf


def bracket(n, directive):
    return f".Lpad_before_{n}:\n", directive, f".Lpad_after_{n}:\n"


def positions(obj):
    return {s["name"]: (s["shndx"], s["value"]) for s in Elf(obj).syms}


def is_empty(locs, n):
    return locs[f".Lpad_before_{n}"] == locs[f".Lpad_after_{n}"]


def find(asm):
    marked = []
    sites = []
    in_function = False
    for n, line in enumerate(Path(asm).read_text().splitlines(keepends=True), 1):
        directive = line.strip()
        if directive == ".cfi_startproc":
            in_function = True
        elif directive.startswith(".Lfunc_end"):
            in_function = False
        if in_function and directive.split() == [".p2align", "4"]:
            sites.append(n)
            marked.extend(bracket(n, line))
        else:
            marked.append(line)

    with tempfile.TemporaryDirectory() as work:
        src = Path(work) / "marked.s"
        obj = Path(work) / "marked.o"
        src.write_text("".join(marked))
        subprocess.run([
            "clang", "--target=x86_64-unknown-none", "-Wa,-L,-mrelax-relocations=no",
            "-c", src, "-o", obj,
        ], check=True)
        locs = positions(obj)
    for n in sites:
        if is_empty(locs, n):
            print(n)


def read_sites(table):
    return set(map(int, Path(table).read_text().split()))


def restore(asm, names, table, printed):
    # A zero-byte alignment can still affect the assembler's short-branch relaxation.
    # Restore it as a layout directive, not as an instruction in the Kraken program.
    names = dict(row.split() for row in Path(names).read_text().splitlines())
    sites = read_sites(table)
    lines = Path(asm).read_text().splitlines()
    labels = {}
    short = None
    for n, line in enumerate(lines, 1):
        if line.endswith(":") and not line.startswith(".L"):
            short = names.get(line[:-1])
        if n in sites:
            label = re.fullmatch(r"\.LBB\d+_(\d+):", lines[n].strip())
            if short is None or label is None:
                raise SystemExit(f"{asm}:{n}: empty alignment is not at a named block")
            labels[f".L{short}_{label[1]}:"] = n
    for line in Path(printed).read_text().splitlines(keepends=True):
        n = labels.pop(line.strip(), None)
        if n is not None:
            sys.stdout.writelines(bracket(n, "\t.p2align 4\n"))
        sys.stdout.write(line)
    if labels:
        raise SystemExit(f"{printed}: missing empty alignment labels: {', '.join(labels)}")


def check(table, obj):
    locs = positions(obj)
    for n in sorted(read_sites(table)):
        if not is_empty(locs, n):
            raise SystemExit(f"{obj}: restored alignment for source line {n} emits bytes")


if __name__ == "__main__":
    {"find": find, "restore": restore, "check": check}[sys.argv[1]](*sys.argv[2:])

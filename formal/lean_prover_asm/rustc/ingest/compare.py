#!/usr/bin/env python3
"""Compares an entry point assembled from its ingested program with rustc's object file, by
`formal/lean_sig_asm/rustc/ingest/compare.py`, for a program that holds one function of rustc's assembly.

  python3 -I compare.py --data RUSTC.s INGESTED.s
  python3 -I compare.py [--entry=NAME]... [--allow-extern=NAME]... RUSTC.o INGESTED.o

An entry point's program holds neither the functions it calls nor the data its panic passes (a message and a
source location), which rustc's assembly defines beside it. Each is compared as follows.

* A function named with `--allow-extern=`, or a panic entry of `core` (that script's `PANIC_SUFFIXES`), is
  compared by name in both files: a relocation of RUSTC.o against it is read as one against an undefined symbol,
  which is what it is in INGESTED.o. A relocation of INGESTED.o against any other undefined symbol is a mismatch,
  as it is there.
* `--data` prints the data items of RUSTC.s (each from its `.type NAME,@object` line to its `.size` line, under
  its section) that INGESTED.s names and does not define, and those they name in turn. `faithful.sh` appends them
  to INGESTED.s before assembling it: a label with no definition does not assemble. The comparison of such an
  item's contents is then of rustc's bytes with themselves; the offset, the type and the addend of each
  relocation against it are the ingested program's.

Everything else is that script's comparison, whose docstring says what is compared.
"""

import importlib.util
import os
import re
import sys

LABEL = re.compile(r"\.Lanon\.[0-9a-f]+\.\d+")
SHARED = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../lean_sig_asm/rustc/ingest/compare.py")


def data_items(lines):
    """Each data item of rustc's assembly: label -> its lines, the directive of its section first."""
    items, section, k = {}, None, 0
    while k < len(lines):
        m = re.fullmatch(r"\t\.type\t(\S+),@object", lines[k])
        end = next(j for j in range(k, len(lines)) if lines[j].startswith(f"\t.size\t{m.group(1)},")) if m else k
        section = next((l for l in reversed(lines[k:end + 1]) if l.startswith("\t.section")), section)
        if m:
            items[m.group(1)] = [section] + [l for l in lines[k:end + 1] if not l.startswith("\t.section")]
        k = end + 1
    return items


def data(rustc_path, ingested_path):
    items = data_items(open(rustc_path).read().split("\n"))
    ingested = open(ingested_path).read()
    defined = {l[:-1] for l in ingested.split("\n") if l.endswith(":")}
    todo, out = sorted(set(LABEL.findall(ingested)) - defined), []
    while todo:
        label = todo.pop(0)
        if label not in items:
            raise SystemExit(f"{ingested_path}: {label} is not a data item of {rustc_path}")
        defined.add(label)
        out += items[label]
        todo += sorted(set(LABEL.findall("\n".join(items[label]))) - defined - set(todo))
    print("\n".join(out))


def main():
    args = sys.argv[1:]
    if len(args) == 3 and args[0] == "--data":
        return data(args[1], args[2])
    spec = importlib.util.spec_from_file_location("shared_compare", SHARED)
    shared = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shared)
    extern = {a.split("=", 1)[1] for a in args if a.startswith("--allow-extern=")}

    class Elf(shared.Elf):
        def target(self, symidx, addend, depth=0, reached=None):
            t = super().target(symidx, addend, depth, reached)
            if t[0] == "symbol" and (t[1] in extern or t[1].endswith(shared.PANIC_SUFFIXES)):
                return ("undefined",) + t[1:]
            return t

    if len(args) < 2 or any(a.startswith("-") and not a.startswith(("--entry=", "--allow-extern=")) for a in args):
        raise SystemExit(__doc__)
    sys.argv += [f"--allow-extern={n}" for n in shared.Elf(args[-2]).functions() if n.endswith(shared.PANIC_SUFFIXES)]
    shared.Elf = Elf
    shared.__doc__ = __doc__
    shared.main()


if __name__ == "__main__":
    main()

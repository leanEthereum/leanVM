#!/usr/bin/env python3
"""The instruction forms of the pinned assembly, for the Kraken gap report (`gaps.sh`).

Usage: forms.py ASM OUT_DIR

Writes OUT_DIR/forms.txt, one normalized instruction per line (labels and symbols renamed, numbers collapsed, so
that lines differing only there share a form), OUT_DIR/uses.tsv: form (its tab written as two spaces), function symbol, count,
and OUT_DIR/calls.tsv: caller, callee, for each function and each symbol it calls or tail-jumps to directly or through
its GOT slot (`*sym@GOTPCREL(%rip)`).
"""

import collections
import re
import sys

LABEL = re.compile(r"^([A-Za-z_.$][A-Za-z0-9_.$]*):")
# A symbol or local label as an operand, with its relocation suffix kept.
SYMBOL = re.compile(r"(?<![%\w.$])(\$?)(\.?[A-Za-z_][A-Za-z0-9_.$]*)(@[A-Za-z]+)?")
NUMBER = re.compile(r"(?<![\w%])-?(0x[0-9a-fA-F]+|\d+)\b")


PREFIXES = {"lock", "rep", "repe", "repz", "repne", "repnz"}


def normalize(line: str) -> str:
    # LLVM spells out a `rep` string move's prefix and operands; the ingestion reads the bare mnemonic.
    if line.startswith("rep;"):
        return line.split()[0].replace(";", " ")
    words = line.split(None, 1)
    mnemonic, operands = words[0], words[1] if len(words) > 1 else ""
    # A prefix is printed as its own word before the instruction's mnemonic.
    if mnemonic in PREFIXES and operands:
        inner = operands.split(None, 1)
        mnemonic, operands = f"{mnemonic} {inner[0]}", inner[1] if len(inner) > 1 else ""
    if not operands:
        return mnemonic

    def sym(m: re.Match) -> str:
        return m.group(1) + "sym" + (m.group(3) or "")

    operands = SYMBOL.sub(sym, operands)
    operands = NUMBER.sub(lambda m: "1" if not m.group(0).startswith("-") else "-1", operands)
    return f"{mnemonic}\t{operands}"


def main() -> None:
    asm, out = sys.argv[1], sys.argv[2]
    uses: collections.Counter = collections.Counter()
    calls: set[tuple[str, str]] = set()
    fn = None
    for raw in open(asm, encoding="utf-8"):
        line = raw.rstrip("\n")
        m = LABEL.match(line)
        if m:
            if not m.group(1).startswith(".L"):
                fn = m.group(1)
            continue
        body = line.split("#", 1)[0].rstrip()
        if not body.startswith("\t") or body.startswith("\t."):
            continue
        uses[(normalize(body.strip()), fn)] += 1
        words = body.split()
        if len(words) == 2 and words[0] in ("call", "callq", "jmp", "jmpq"):
            target = words[1]
            if target.startswith("*") and target.endswith("@GOTPCREL(%rip)"):
                target = target[1:]
            if not target.startswith(("*", ".L")):
                calls.add((fn, target.split("@", 1)[0]))
    forms = sorted({f for f, _ in uses})
    with open(f"{out}/forms.txt", "w", encoding="utf-8") as f:
        f.writelines(form + "\n" for form in forms)
    with open(f"{out}/uses.tsv", "w", encoding="utf-8") as f:
        for (form, fn_), n in sorted(uses.items()):
            f.write(f"{form.replace(chr(9), '  ')}\t{fn_}\t{n}\n")
    with open(f"{out}/calls.tsv", "w", encoding="utf-8") as f:
        f.writelines(f"{a}\t{b}\n" for a, b in sorted(calls))
    print(f"{len(forms)} forms, {sum(uses.values())} instructions", file=sys.stderr)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""The two sides of `faithful.sh`'s comparison.

Usage: split.py ASM NAMES PRINTED OBJDUMP RUSTC_OUT RUSTC_OBJ INGESTED_OUT

RUSTC_OUT gets, for each ingested function of NAMES, its text in ASM (from its label to its `.Lfunc_end`, without
call-frame and debug directives) in a section `.text.<symbol>` of its own; clang assembles it to RUSTC_OBJ, the bytes
rustc ships. INGESTED_OUT gets PRINTED (Kraken's print of the same functions). In both, each local label one side
refers to and neither defines (data: `.LCPI0_0`) loses its `.` and becomes an undefined symbol, so the relocations
name it on both sides.

A function NAMES gives a cut label (a fifth column) is ingested up to that label (`ingest_x64_prover_cut`): RUSTC_OUT
gets its text up to and including the label, which the function must define once, and PRINTED's section of it must
end at a label.

A direct jump (`jmp`, `jcc`) has a short (rel8) and a long (rel32) encoding. Kraken's program does not choose one (its
layout's `instrSize` does), and the assembler's choice depends on the padding before the target: rustc's text keeps
the alignment directives that pad zero bytes, which the ingestion drops, and the assembler can widen a jump over one
whose padding it had not yet settled. So each direct jump of PRINTED gets the width of its counterpart in RUSTC_OBJ
(OBJDUMP's disassembly of it, the k-th direct jump of a function for the k-th): a long one is printed with the
`{disp32}` pseudo-prefix. The width is all it takes; the jump's opcode and target still compare.
"""

import re
import subprocess
import sys

LOCAL = re.compile(r"\.L[A-Za-z0-9_$.]+")
# The directives rustc's side drops: call-frame ones (`.cfi_*`), and by their exact name the debug-line and symbol
# ones, which emit nothing in the function's section; the ingestion drops the same (`RustcIngest.X64`'s
# `bodyDirective`).
DROP_PREFIX = ".cfi_"
DROP = {".file", ".loc", ".type", ".size"}
SECTION = re.compile(r'^\t\.section \.text\.(\S+),"ax",@progbits$')
# A direct jump of Kraken's print: a `j` mnemonic whose operand is a label, not `*` and a register or memory.
PRINTED_JUMP = re.compile(r"^\t(j[a-z]+) (?!\*)")


def rustc_jumps(objdump: str, obj: str) -> dict[str, list[bool]]:
    """Per function symbol, whether each of its direct jumps in `obj` is long (`e9`, `0f 8x`), in order."""
    dis = subprocess.run([objdump, "-d", obj], capture_output=True, text=True, check=True).stdout
    jumps: dict[str, list[bool]] = {}
    sym = None
    for l in dis.splitlines():
        m = re.match(r"^Disassembly of section \.text\.(\S+):$", l)
        if m:
            sym = m.group(1)
            jumps[sym] = []
            continue
        cols = l.split("\t")
        if sym is None or len(cols) < 3 or not re.match(r"^\s*[0-9a-f]+:", cols[0]):
            continue
        if cols[1].startswith("j") and not cols[2].startswith("*"):
            code = cols[0].split(":", 1)[1].split()
            jumps[sym].append(code[0] == "e9" or (code[0] == "0f" and code[1][0] == "8"))
    return jumps


def widen(printed: str, jumps: dict[str, list[bool]]) -> str:
    """`printed` with each direct jump that is long in `jumps` prefixed `{disp32}`."""
    out, sym, k = [], None, 0
    for l in printed.split("\n"):
        m = SECTION.match(l)
        if m:
            if sym is not None and k != len(jumps[sym]):
                sys.exit(f"{sym}: {len(jumps[sym])} direct jumps in rustc's text, {k} in Kraken's print")
            sym, k = m.group(1), 0
        elif PRINTED_JUMP.match(l):
            if k >= len(jumps[sym]):
                sys.exit(f"{sym}: {len(jumps[sym])} direct jumps in rustc's text, more in Kraken's print")
            if jumps[sym][k]:
                l = "\t{disp32} " + l[1:]
            k += 1
        out.append(l)
    if sym is not None and k != len(jumps[sym]):
            sys.exit(f"{sym}: {len(jumps[sym])} direct jumps in rustc's text, {k} in Kraken's print")
    return "\n".join(out)


def check_cut_ends(printed: str, cuts: dict[str, str]) -> None:
    """Each section of `printed` that prints a function of `cuts` ends at a label (the cut label, renamed)."""
    last: dict[str, str] = {}
    sym = None
    for l in printed.split("\n"):
        m = SECTION.match(l)
        if m:
            sym = m.group(1)
        elif sym is not None and l.strip():
            last[sym] = l
    for sym in cuts:
        if not last.get(sym, "").endswith(":") or last[sym].startswith("\t"):
            sys.exit(f"{sym}: Kraken's print does not end at a label, but the function is ingested up to {cuts[sym]}")


def main() -> None:
    asm, names, printed, objdump, rustc_out, rustc_obj, ingested_out = sys.argv[1:8]
    rows = [l.split() for l in open(names, encoding="utf-8") if not l.startswith("#")]
    ingested = [r[0] for r in rows if r[3] == "1"]
    cuts = {r[0]: r[4] for r in rows if r[3] == "1" and len(r) > 4}
    lines = open(asm, encoding="utf-8").read().split("\n")
    start = {l[:-1]: i for i, l in enumerate(lines) if l.endswith(":") and not l.startswith((".", "\t", " "))}
    chunks = []
    for sym in ingested:
        i = start[sym]
        end = next(j for j in range(i, len(lines)) if lines[j].strip().startswith(".Lfunc_end"))
        if sym in cuts:
            at = [j for j in range(i, end) if lines[j].strip() == f"{cuts[sym]}:"]
            if len(at) != 1:
                sys.exit(f"{sym}: the cut label {cuts[sym]} is defined {len(at)} times in rustc's text, not once")
            end = at[0] + 1  # the tail dropped is exactly the lines after the label
        body = []
        for l in lines[i:end]:
            s = l.strip()
            words = s.split(None, 1)
            if not (s.startswith(DROP_PREFIX) or (words and words[0] in DROP)):
                body.append(l)
        chunks.append(f'\t.section .text.{sym},"ax",@progbits\n\t.p2align 4\n' + "\n".join(body) + "\n")
    rustc = "".join(chunks)
    mine = open(printed, encoding="utf-8").read()
    check_cut_ends(mine, cuts)

    def defined(text: str) -> set[str]:
        return {m.group(1) for m in re.finditer(r"^(\.L[A-Za-z0-9_$.]+):", text, re.M)}

    def externalize(text: str) -> str:
        own = defined(text)
        return LOCAL.sub(lambda m: m.group(0) if m.group(0) in own else m.group(0)[1:], text)

    open(rustc_out, "w", encoding="utf-8").write(externalize(rustc))
    subprocess.run(["clang", "--target=x86_64-unknown-linux-gnu", "-c", rustc_out, "-o", rustc_obj], check=True)
    open(ingested_out, "w", encoding="utf-8").write(widen(externalize(mine), rustc_jumps(objdump, rustc_obj)))


if __name__ == "__main__":
    main()

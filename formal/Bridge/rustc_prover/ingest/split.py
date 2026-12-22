#!/usr/bin/env python3
"""The two sides of `faithful.sh`'s comparison.

Usage: split.py ASM NAMES PRINTED RUSTC_OUT INGESTED_OUT

RUSTC_OUT gets, for each ingested function of NAMES, its text in ASM (from its label to its `.Lfunc_end`, without
call-frame and debug directives) in a section `.text.<symbol>` of its own. INGESTED_OUT gets PRINTED (Kraken's print
of the same functions). In both, each local label one side refers to and neither defines (data: `.LCPI0_0`) loses its
`.` and becomes an undefined symbol, so the relocations name it on both sides.
"""

import os
import re
import sys

LOCAL = re.compile(r"\.L[A-Za-z0-9_$.]+")
DROP = (".cfi_", ".file", ".loc", ".type", ".size")


def main() -> None:
    asm, names, printed, rustc_out, ingested_out = sys.argv[1:6]
    ingested = [l.split()[0] for l in open(names, encoding="utf-8")
                if not l.startswith("#") and l.split()[3] == "1"]
    # The alignment directives that pad zero bytes, which the ingestion drops (`prover-x86_64.aligns`, which
    # `wrappers.sh` writes): dropped from rustc's text too, as the assembler would otherwise relax a jump over one to
    # its longer form, which the ingested text, without the directive, does not need.
    zero = {}
    for l in open(os.path.join(os.path.dirname(names), "prover-x86_64.aligns"), encoding="utf-8"):
        if not l.startswith("#"):
            sym, _, idx = l.split()
            zero[sym] = set() if idx == "-" else {int(i) for i in idx.split(",")}
    lines = open(asm, encoding="utf-8").read().split("\n")
    start = {l[:-1]: i for i, l in enumerate(lines) if l.endswith(":") and not l.startswith((".", "\t", " "))}
    chunks = []
    for sym in ingested:
        i = start[sym]
        body = []
        aligns = 0
        for l in lines[i:]:
            s = l.strip()
            if s.startswith(".Lfunc_end"):
                break
            if s.startswith(".p2align"):
                aligns += 1
                if aligns - 1 in zero.get(sym, ()):
                    continue
            if not s.startswith(DROP):
                body.append(l)
        chunks.append(f'\t.section .text.{sym},"ax",@progbits\n\t.p2align 4\n' + "\n".join(body) + "\n")
    rustc = "".join(chunks)
    mine = open(printed, encoding="utf-8").read()

    def defined(text: str) -> set[str]:
        return {m.group(1) for m in re.finditer(r"^(\.L[A-Za-z0-9_$.]+):", text, re.M)}

    def separate(text: str) -> str:
        """Gives each function's own local labels a suffix of its place, as the ingestion names them by the function's
        short name, which two functions of different directories share."""
        out = []
        for i, chunk in enumerate(text.split("\t.section ")[1:]):
            chunk = "\t.section " + chunk
            own = defined(chunk)
            out.append(LOCAL.sub(lambda m: f"{m.group(0)}.f{i}" if m.group(0) in own else m.group(0), chunk))
        return "".join(out)

    def externalize(text: str) -> str:
        own = defined(text)
        return LOCAL.sub(lambda m: m.group(0) if m.group(0) in own else m.group(0)[1:], text)

    open(rustc_out, "w", encoding="utf-8").write(externalize(rustc))
    open(ingested_out, "w", encoding="utf-8").write(externalize(separate(mine)))


if __name__ == "__main__":
    main()

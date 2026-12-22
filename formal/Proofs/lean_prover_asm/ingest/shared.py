#!/usr/bin/env python3
"""The functions the transcript's assembly shares with the signature verifiers' have the same instructions.

  python3 -I shared.py TRANSCRIPT.s SIGNATURES.s

`keccak_f`, `memcpy` and `memset` are proved in `formal/Proofs/lean_sig_asm` on the programs ingested from
`formal/Bridge/rustc/asm/signatures-*.s`. The transcript's theorems place those programs, so the transcript's own copies
must be the same instructions: this compares each function's lines in the two files, after removing the CFI
directives and renaming the block labels (`.LBB<n>_`) and the round constants' label (`.Lanon.<hash>.<n>`), which
number the functions and the data of their own file. It also checks that the two round-constant tables hold the
same bytes. Fails, printing the first difference, otherwise.
"""
import re
import sys

SHARED = ["_RNvCsndc0WgnAaH_9keccak2568keccak_f", "memcpy", "memset"]


def body(lines, symbol):
    """The lines of `symbol`, from the one after its label to the end of the function."""
    start = lines.index(symbol + ":")
    out = []
    for line in lines[start + 1 :]:
        if line.startswith(".Lfunc_end"):
            if not out:
                raise SystemExit(f"{symbol}: an empty body")
            return out
        if ".cfi_" in line or line.startswith(".Lfunc_begin"):
            continue
        line = re.sub(r"\.LBB\d+_", ".LBB_", line)
        out.append(re.sub(r"\.Lanon\.[0-9a-f]+\.\d+", ".Lanon", line))
    raise SystemExit(f"{symbol}: no end of function")


def table(lines, function):
    """The data lines at the label `function` loads its constants from."""
    labels = {m.group(0) for line in function for m in [re.search(r"\.Lanon\.[0-9a-f]+\.\d+", line)] if m}
    if len(labels) != 1:
        raise SystemExit(f"expected one data label, found {sorted(labels)}")
    start = lines.index(labels.pop() + ":")
    out = []
    for line in lines[start + 1 :]:
        if not line.startswith("\t.") or line.startswith("\t.size"):
            return out
        out.append(line)
    return out


def raw(lines, symbol):
    start = lines.index(symbol + ":")
    end = next(i for i in range(start, len(lines)) if lines[i].startswith(".Lfunc_end"))
    return lines[start:end]


def main():
    ours = open(sys.argv[1]).read().split("\n")
    theirs = open(sys.argv[2]).read().split("\n")
    for symbol in SHARED:
        a, b = body(ours, symbol), body(theirs, symbol)
        if a != b:
            for i, (x, y) in enumerate(zip(a, b)):
                if x != y:
                    raise SystemExit(f"{symbol} differs at its line {i}:\n  {x}\n  {y}")
            raise SystemExit(f"{symbol} differs in length: {len(a)} and {len(b)} lines")
    a, b = table(ours, raw(ours, SHARED[0])), table(theirs, raw(theirs, SHARED[0]))
    if a != b or not a:
        raise SystemExit("the round constants differ")
    print(f"{sys.argv[1]}: keccak_f, memcpy, memset and the round constants are those of {sys.argv[2]}")


main()

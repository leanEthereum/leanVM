#!/usr/bin/env python3
"""Prints the lean_vm theorems whose axioms are checked from outside the build (lean_vm/axiom-pins.txt),
after checking that every lean_vm theorem statement.tex cites is among them.

  python3 -I tools/cited-pins.py      (CI and check-all.sh pass its output to tools/axiom-footprint.sh)

A citation `\\lean{X}` is a lean_vm theorem when a `theorem` of `lean_vm/LeanVM` has X's last component as
its name's, and no `Statement/` declaration does.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|public)\s+)*(theorem|lemma|def|abbrev|structure|"
                  r"inductive|instance|noncomputable def|class)\s+([^\s(:{\[]+)", re.M)
# The theorems `kernel_rfl x` and `kernel_lit x` (its `x_eq`) add.
KERNEL = re.compile(r"^\s*(?:private\s+)?kernel_(rfl|lit)\s+(?:compiled\s+)?([^\s(:{\[]+)", re.M)


def last(name):
    return name.split(".")[-1]


def declared(top, kinds):
    names = set()
    for d, _, files in os.walk(top):
        if ".lake" in d:
            continue
        for f in files:
            if f.endswith(".lean"):
                with open(os.path.join(d, f), encoding="utf-8") as h:
                    text = h.read()
                names |= {last(n) for k, n in DECL.findall(text) if k in kinds}
                if "theorem" in kinds:
                    names |= {last(n) + ("_eq" if k == "lit" else "") for k, n in KERNEL.findall(text)}
    return names


def main():
    with open(os.path.join(ROOT, "lean_vm", "axiom-pins.txt"), encoding="utf-8") as h:
        pins = [l.strip() for l in h if l.strip() and not l.startswith("#")]
    with open(os.path.join(ROOT, "statement.tex"), encoding="utf-8") as h:
        cited = {c.replace("\\_", "_") for c in re.findall(r"\\lean\{([^}]*)\}", h.read())}
    theorems = declared(os.path.join(ROOT, "lean_vm", "LeanVM"), {"theorem", "lemma"})
    statement = declared(os.path.join(ROOT, "Statement"), {"theorem", "lemma", "def", "abbrev", "structure",
                                                          "inductive", "instance", "noncomputable def", "class"})
    pinned = {last(p) for p in pins}
    missing = sorted(c for c in cited
                     if last(c) in theorems and last(c) not in statement and last(c) not in pinned)
    if missing:
        sys.exit("statement.tex cites lean_vm theorems missing from lean_vm/axiom-pins.txt: "
                 + ", ".join(missing))
    print("\n".join(pins))


main()

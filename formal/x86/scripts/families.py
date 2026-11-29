#!/usr/bin/env python3
"""Group the program's functions (X86/Code/F/*.lean) into families of copies.

Each function's directives are normalized at increasing levels and functions with equal normal forms grouped:
  local    its own labels renamed canonically (order of first use), every other label kept: the same code, the
           same callees and data (the transfer `X86.Cfg.Copy` applies with nothing more);
  labels   every label renamed canonically: callees and tables may differ, consistently;
  imm      also every immediate, byte array and data size abstracted;
  regs     also the registers renamed canonically (order of first use).
A family is printed when it has an unproved member. Proved functions are those named `X86.Code.F.<Name>.offset` in
X86/Pilot/{Program,GrowProgram,CopyProgram}.lean.

Usage: families.py [--code DIR] [--pilot DIR] [--level local|labels|imm|regs ...] [--min N] [--pairs] [--near R]
  --pairs prints, for each family, every unproved member's swaps onto a proved member's, as `X86.Cfg.CopySwap`'s
  `LabelPerm.swaps` takes them; --copy G=F prints them for any two functions equal modulo labels;
  --near R prints, for each unproved function, the most similar other function at level `regs` (difflib ratio over
  the directives, at least R): near copies, where one proof with a few parameters might cover both.
"""

import argparse
import difflib
import os
import re
import sys
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
LEVELS = ["local", "labels", "imm", "regs"]

STR = re.compile(r'"((?:[^"\\]|\\.)*)"')
DEF = re.compile(r'Directive\.label Instr ConstExpr "((?:[^"\\]|\\.)*)"')
IMM = re.compile(r"\((-?\d+) : (Int64|Nat|UInt8)\)")
BYTES = re.compile(r"ByteArray\.mk #\[[^\]]*\]")
REG = re.compile(r"\b(Reg64|RegMm)\.([a-z0-9]+)\b")


def directives(path):
    """The function's directives, as Lean terms, in order (the generated comments dropped)."""
    out = []
    with open(path) as f:
        for line in f:
            if not line.startswith("  @Kraken.Directive."):
                continue
            term = line.rstrip("\n")
            i = term.find("  -- ")
            if i >= 0:
                term = term[:i]
            out.append(term.strip().rstrip(","))
    return out


def is_instr(d):
    return d.startswith("@Kraken.Directive.instr")


def normalize(ds, level):
    """The normal form at `level`, and the labels in order of first use (canonical index = position)."""
    own = set()
    for d in ds:
        m = DEF.search(d)
        if m:
            own.add(m.group(1))
    names, order = {}, []
    regs = {}

    def lab(m):
        s = m.group(1)
        if level == "local" and s not in own:
            return '"' + s + '"'
        if s not in names:
            names[s] = len(names)
            order.append(s)
        return '"%s%d"' % ("L" if s in own else "E", names[s])

    def reg(m):
        k = m.group(0)
        if k not in regs:
            regs[k] = "%s.r%d" % (m.group(1), len(regs))
        return regs[k]

    out = []
    for d in ds:
        d = STR.sub(lab, d)
        if LEVELS.index(level) >= LEVELS.index("imm"):
            d = IMM.sub(lambda m: "(_ : %s)" % m.group(2), d)
            d = BYTES.sub("ByteArray.mk _", d)
        if level == "regs":
            d = REG.sub(reg, d)
        out.append(d)
    if level == "local":
        order = [s for s in dict.fromkeys(STR.findall("\n".join(ds))) if s in own]
    return "\n".join(out), order


def swaps(g, f, og, of, syms):
    """`LabelPerm.swaps` onto `f` for its copy `g`: each label of `g` paired with `f`'s at its place."""

    def lit(x):
        return "X86.Code.F.%s.sym" % syms[x] if x in syms else '"%s"' % x

    ps = ["(%s, %s)" % (lit(x), lit(y)) for x, y in zip(og, of) if x != y]
    out, line = ["-- %s onto %s" % (g, f), "abbrev π : LabelPerm := .swaps ["], "  "
    for i, q in enumerate(ps):
        q += "," if i + 1 < len(ps) else "]"
        if len(line) + len(q) > 118:
            out.append(line.rstrip())
            line = "  "
        line += q + " "
    out.append(line.rstrip())
    return "\n".join(out)


def proved_names(pilot):
    names = set()
    for fn in ("Program.lean", "GrowProgram.lean", "CopyProgram.lean"):
        p = os.path.join(pilot, fn)
        if os.path.exists(p):
            with open(p) as f:
                names |= set(re.findall(r"X86\.Code\.F\.([A-Za-z0-9_]+)\.offset", f.read()))
    return names


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--code", default=os.path.join(ROOT, "X86", "Code", "F"))
    ap.add_argument("--pilot", default=os.path.join(ROOT, "X86", "Pilot"))
    ap.add_argument("--level", action="append", choices=LEVELS)
    ap.add_argument("--min", type=int, default=2, help="smallest family printed")
    ap.add_argument("--pairs", action="store_true")
    ap.add_argument("--copy", action="append", default=[], metavar="G=F")
    ap.add_argument("--near", type=float)
    a = ap.parse_args()
    levels = a.level or LEVELS
    proved = proved_names(a.pilot)
    fns, syms = {}, {}
    for fn in sorted(os.listdir(a.code)):
        if fn.endswith(".lean"):
            fns[fn[:-5]] = directives(os.path.join(a.code, fn))
            with open(os.path.join(a.code, fn)) as h:
                m = re.search(r'^def sym : String := "([^"]*)"', h.read(), re.M)
            if m:
                syms[m.group(1)] = fn[:-5]
    size = {n: sum(map(is_instr, ds)) for n, ds in fns.items()}
    print("%d functions, %d proved, %d instructions" % (len(fns), len(proved & set(fns)), sum(size.values())))
    norms = {}
    for level in levels:
        groups = defaultdict(list)
        for n, ds in fns.items():
            key, order = normalize(ds, level)
            norms[(level, n)] = order
            groups[key].append(n)
        fams = [sorted(g) for g in groups.values() if len(g) >= a.min and any(m not in proved for m in g)]
        fams.sort(key=lambda g: (-sum(size[m] for m in g if m not in proved), g[0]))
        print()
        print("## level %s: %d families with an unproved member" % (level, len(fams)))
        print("| size | instrs each | proved | unproved instrs | members (* proved) |")
        print("| --- | --- | --- | --- | --- |")
        for g in fams:
            pv = [m for m in g if m in proved]
            un = sum(size[m] for m in g if m not in proved)
            mem = " ".join(m + ("*" if m in proved else "") for m in g)
            print("| %d | %d | %d | %d | %s |" % (len(g), size[g[0]], len(pv), un, mem))
        if a.pairs and level in ("local", "labels"):
            for g in fams:
                pv = [m for m in g if m in proved]
                for m in g:
                    if pv and m not in proved:
                        print(swaps(m, pv[0], norms[(level, m)], norms[(level, pv[0])], syms))
    for c in a.copy:
        g, f = c.split("=")
        kg, og = normalize(fns[g], "labels")
        kf, of = normalize(fns[f], "labels")
        print(swaps(g, f, og, of, syms) if kg == kf else "-- %s is not a copy of %s modulo labels" % (g, f))
    if a.near is not None:
        regs = {n: normalize(ds, "regs")[0].split("\n") for n, ds in fns.items()}
        print()
        print("## near copies (ratio >= %.2f)" % a.near)
        print("| unproved | instrs | nearest | proved | ratio |")
        print("| --- | --- | --- | --- | --- |")
        rows = []
        for n in fns:
            if n in proved or size[n] < 4:
                continue
            best = (0.0, None)
            for m in fns:
                if m == n or not 0.5 <= len(regs[m]) / max(1, len(regs[n])) <= 2:
                    continue
                sm = difflib.SequenceMatcher(None, regs[n], regs[m], autojunk=False)
                if sm.real_quick_ratio() <= best[0] or sm.quick_ratio() <= best[0]:
                    continue
                r = sm.ratio()
                if r > best[0]:
                    best = (r, m)
            if best[1] and best[0] >= a.near:
                rows.append((-best[0], n, best[1]))
        for r, n, m in sorted(rows):
            print("| %s | %d | %s | %s | %.2f |" % (n, size[n], m, "yes" if m in proved else "no", -r))
    return 0


if __name__ == "__main__":
    sys.exit(main())

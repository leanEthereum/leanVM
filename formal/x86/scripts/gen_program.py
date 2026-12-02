#!/usr/bin/env python3
"""Program theorems composed mechanically from function-level contracts (autoproof-design.md section 18).

    python3 -I scripts/gen_program.py report ROOT [--callees FILE]
    python3 -I scripts/gen_program.py gen ROOT [--regen F,G|--regen-all] [-o FILE] [--callees FILE]
    python3 -I scripts/gen_program.py census [--callees FILE]
    python3 -I scripts/gen_program.py audit [--callees FILE]
    python3 -I scripts/gen_program.py mtwrap [-o FILE]

(from formal/x86). ROOT is a function's ingest name (`Fors_fors_recover_532f93ae`).

A function `f` is *proved* when it has a **function-level contract**: a theorem in a file that opens
`X86.Code.F.f` (a bare `open`), whose binders start with `(hp : Placed code k)` and whose conclusion is
`Spec (Host.addrOf k) PRE POST`; every other explicit binder is a callee contract
(`Spec (Labels.label X86.Code.F.g.sym) P Q`, possibly under `∀ x y,`), a libc contract (`Spec (Labels.label "malloc")
..`), a standard fact (`Alloc.Libc`, `ExtFs`, `0 < AllocModel.size`) or a parameter of the contract (`hs : List Strm`).
A **program theorem** of `f` is a theorem concluding `Spec (Host.addrOf X86.Code.F.f.offset) PRE POST` (any file).

`gen` walks ROOT's callee tree (callees.json) bottom-up and, for every function with a function-level contract and no
program theorem of that contract (or named by --regen), writes one: the contract at `f`'s placement, each callee
contract discharged by `Spec.at_entry (X86.Code.F.g.placed h) X86.Code.F.g.entry_at (THM ...)`, THM a program
theorem of `g` whose PRE/POST match (bound variables and theorem parameters unify; data arguments are `_`, numeric side
conditions `(by omega)`, Lean elaborates against the callee's expected type), libc contracts by `Alloc.Libc`'s
lemmas. Hypotheses it cannot discharge become hypotheses of the generated theorem and are reported.
`report` prints, per function of the tree: EXISTS (program theorem), GEN (would be generated), MISSING (no
function-level contract), and per callee hypothesis how it is met or why not (MISMATCH: the callee has program theorems,
none with this PRE/POST, e.g. a classic `Pre` where the caller wants `PreV`; HOST: only over `[XHost]`, not usable in
the view host of the multithreaded statement). `census` prints the counts over every function of callees.json;
`audit` regenerates (in memory) every function with a contract and prints every callee hypothesis's resolution.
`mtwrap` writes, for every `map_collect` task wrapper (`AutoMC*TProgram.lean`) whose task has a confined contract
(`SpecW`) with the same `PRE`/`POST`, its contract in the view host (`CompMT.MCW.specTW`), and reports the others
(`AVOID=M1,M2` skips confined contracts from those modules, to keep a build's import cone small).
`CODE=` the generated `X86/Code/F` directory resolves callee labels written as string literals.
Lean is the judge: the generated file is only proposed text; a wrong match fails to elaborate.
"""
import json
import os
import re
import sys

X = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ROOTS = [os.path.join(X, "X86")]
LIBC_TRAPS = {"Memcpy": "memcpy", "Memset": "memset", "Memmove": "memmove"}
OPEN = {"(": ")", "[": "]", "{": "}", "⦃": "⦄", "⟨": "⟩"}
STD = {
    "Host.prog = X86.Code.prog": "h",
    "Alloc.Libc": "hlibc",
    "ExtFs": "hlibc.fsKept",
    "0 < AllocModel.size": "hsz",
}
STD_BINDER = {"h": "(h : Host.prog = X86.Code.prog)", "hlibc": "(hlibc : Alloc.Libc)",
              "hsz": "(hsz : 0 < AllocModel.size)"}
LIBC = {
    ('"malloc"', "MallocPre", "(Success MallocPost)"): "hlibc.mallocOk",
    ('"malloc"', "MallocPre", "MallocPost"): "hlibc.malloc",
    ('"calloc"', "CallocPre", "(Success CallocPost)"): "hlibc.callocOk",
    ('"posix_memalign"', "PosixMemalignPre", "PmSuccess"): "hlibc.posixMemalignOk",
    ('"realloc"', "ReallocPre", "(Success ReallocPost)"): "hlibc.reallocOk",
}


# ---------------------------------------------------------------- Lean scanning

def strip_comments(t):
    out, i, depth, n = [], 0, 0, len(t)
    while i < n:
        if t.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and t.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            out.append("\n" if t[i] == "\n" else " ")
            i += 1
        elif t.startswith("--", i):
            j = t.find("\n", i)
            i = n if j < 0 else j
        elif t[i] == '"':
            j = i + 1
            while j < n and t[j] != '"':
                j += 2 if t[j] == "\\" else 1
            out.append(t[i:j + 1])
            i = j + 1
        else:
            out.append(t[i])
            i += 1
    return "".join(out)


def match_close(s, i):
    """Index of the bracket closing s[i]."""
    stack = []
    j = i
    while j < len(s):
        c = s[j]
        if c in OPEN:
            stack.append(OPEN[c])
        elif stack and c == stack[-1]:
            stack.pop()
            if not stack:
                return j
        j += 1
    return -1


def split_top(s, sep):
    parts, depth, cur = [], 0, []
    for c in s:
        if c in OPEN:
            depth += 1
        elif c in OPEN.values():
            depth -= 1
        if c == sep and depth == 0:
            parts.append("".join(cur))
            cur = []
        else:
            cur.append(c)
    parts.append("".join(cur))
    return parts


def norm(s):
    return " ".join(s.split())


def parse_header(h):
    """`name binders : concl` -> (binders [(kind, names, type)], concl)."""
    h = h.strip()
    binders, i = [], 0
    while i < len(h):
        while i < len(h) and h[i].isspace():
            i += 1
        if i < len(h) and h[i] in OPEN:
            j = match_close(h, i)
            if j < 0:
                return None
            inner = h[i + 1:j]
            kind = h[i]
            parts = split_top(inner, ":")
            if kind == "[":
                binders.append((kind, [], norm(inner)))
            elif len(parts) >= 2:
                names = parts[0].split()
                binders.append((kind, names, norm(":".join(parts[1:]))))
            else:
                binders.append((kind, inner.split(), None))
            i = j + 1
        elif i < len(h) and h[i] == ":":
            return binders, norm(h[i + 1:])
        else:
            return None
    return None


DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*theorem\s+(\S+)", re.M)
NS = re.compile(r"^\s*(namespace|end|section)\b\s*(\S*)", re.M)
NEXT = re.compile(r"\n(theorem|def|abbrev|structure|lemma|instance|end|namespace)\b")


class Thm:
    def __init__(self, **kw):
        self.__dict__.update(kw)


def module_of(path):
    rel = os.path.relpath(path, X)[:-5]
    return rel.replace(os.sep, ".")


def scan_file(path):
    raw = open(path, encoding="utf-8").read()
    t = strip_comments(raw)
    opens_bare = re.findall(r"^open\s+([^\n(]*)$", t, re.M)
    opened_fns = set()
    for line in opens_bare:
        for tok in line.split():
            m = re.fullmatch(r"X86\.Code\.F\.(\w+)", tok)
            if m:
                opened_fns.add(m.group(1))
    open_lines = re.findall(r"^open\b[^\n]*$", t, re.M)
    hosts = re.findall(r"^variable\b[^\n]*$", t, re.M)
    # namespace stack per position
    events = [(m.start(), m.group(1), m.group(2)) for m in NS.finditer(t)]
    thms = []
    for m in DECL.finditer(t):
        start = m.end()
        stack = []
        for pos, kind, name in events:
            if pos > m.start():
                break
            if kind in ("namespace", "section"):
                stack.append((kind, name))
            elif kind == "end" and stack:
                stack.pop()
        ns = ".".join(n for k, n in stack if k == "namespace" and n)
        # header up to `:=` at depth 0
        depth, j = 0, start
        while j < len(t):
            c = t[j]
            if c in OPEN:
                depth += 1
            elif c in OPEN.values():
                depth -= 1
            elif depth == 0 and t.startswith(":=", j):
                break
            elif depth == 0 and NEXT.match(t[j:j + 14]):
                break
            j += 1
        head = t[start:j]
        ph = parse_header(head)
        if ph is None:
            continue
        name = m.group(1)
        if name.startswith("_root_."):
            qual = name[len("_root_."):]
        else:
            qual = (ns + "." + name) if ns else name
        thms.append(Thm(name=name, qual=qual, ns=ns, binders=ph[0], concl=ph[1], file=path,
                        module=module_of(path), opened_fns=opened_fns, open_lines=open_lines, variables=hosts,
                        line=t.count("\n", 0, m.start()) + 1))
    return thms


LABDEF = re.compile(r"^(?:abbrev|def)\s+(\w+)\s*:\s*Label\s*:=\s*(\S+)", re.M)
LABELS = {}


def scan():
    out = []
    for root in ROOTS:
        for dp, dn, fs in os.walk(root):
            if os.path.relpath(dp, X).startswith(os.path.join("X86", "Code")):
                continue
            for f in fs:
                if f.endswith(".lean"):
                    try:
                        path = os.path.join(dp, f)
                        out.extend(scan_file(path))
                        for m in LABDEF.finditer(open(path, encoding="utf-8").read()):
                            LABELS.setdefault(m.group(1), set()).add(m.group(2))
                    except (UnicodeDecodeError, RecursionError):
                        pass
    return out


SPEC_ADDR = re.compile(r"^Spec \(Host\.addrOf X86\.Code\.F\.(\w+)\.offset\) (.*)$")
SPEC_K = re.compile(r"^Spec \(Host\.addrOf k\) (.*)$")
SPEC_LAB = re.compile(r"^Spec \(Labels\.label X86\.Code\.F\.(\w+)\.sym\) (.*)$")
SPECW_ADDR = re.compile(r"^SpecWS? \(Host\.addrOf X86\.Code\.F\.(\w+)\.offset\) (.*)$")
SPEC_LIBC = re.compile(r"^Spec \(Labels\.label (\"[a-z_]+\")\) (.*)$")


def split_args(s):
    s = s.strip()
    args, i = [], 0
    while i < len(s):
        while i < len(s) and s[i].isspace():
            i += 1
        if i >= len(s):
            break
        if s[i] in OPEN:
            j = match_close(s, i)
            args.append(s[i:j + 1])
            i = j + 1
        else:
            j = i
            while j < len(s) and not s[j].isspace():
                j += 1
            args.append(s[i:j])
            i = j
    return args


def two_args(s):
    """Split `A B` (two Lean arguments) at top level."""
    s = s.strip()
    args, i = [], 0
    while i < len(s):
        while i < len(s) and s[i].isspace():
            i += 1
        if i >= len(s):
            break
        if s[i] in OPEN:
            j = match_close(s, i)
            args.append(s[i:j + 1])
            i = j + 1
        else:
            j = i
            while j < len(s) and not s[j].isspace():
                j += 1
            args.append(s[i:j])
            i = j
    if len(args) != 2:
        return None
    return args


def host_of(th):
    kinds = " ".join(b[2] for b in th.binders if b[0] == "[") + " " + " ".join(th.variables)
    if "XHostV" in kinds:
        return "XHostV"
    if "TrapHost" in kinds:
        return "TrapHost"
    if "XHost" in kinds:
        return "XHost"
    return "?"


class Index:
    def __init__(self, thms):
        self.prog = {}    # fn -> [Thm with pre, post]
        self.fnspec = {}  # fn -> [Thm]
        self.libc = {}    # (label, pre, post) -> Thm (a contract at a C library label)
        self.labels = {}  # label abbreviation -> its definition's text
        self.progw = {}   # fn -> [Thm with pre, w, post]: confined contracts (SpecW/SpecWS)
        for th in thms:
            mw = SPECW_ADDR.match(th.concl)
            if mw:
                args = split_args(mw.group(2))
                if len(args) == 3:
                    th.pre, th.w, th.post = args
                    th.host = host_of(th)
                    self.progw.setdefault(mw.group(1), []).append(th)
                continue
            ml = SPEC_LIBC.match(th.concl)
            if ml:
                pq = two_args(ml.group(2))
                if pq:
                    th.pre, th.post = pq
                    th.host = host_of(th)
                    self.libc.setdefault(ml.group(1), []).append(th)
                continue
            m = SPEC_ADDR.match(th.concl)
            if m:
                pq = two_args(m.group(2))
                if pq:
                    th.pre, th.post = pq
                    th.host = host_of(th)
                    self.prog.setdefault(m.group(1), []).append(th)
                continue
            m = SPEC_K.match(th.concl)
            if m and th.binders and th.binders[0][0] == "(" and th.binders[0][2] and \
                    re.fullmatch(r"Placed (code|X86\.Code\.F\.\w+\.code) k", th.binders[0][2]):
                pq = two_args(m.group(1))
                if not pq:
                    continue
                th.pre, th.post = pq
                th.host = host_of(th)
                tm = re.fullmatch(r"Placed X86\.Code\.F\.(\w+)\.code k", th.binders[0][2])
                fns = [tm.group(1)] if tm else sorted(th.opened_fns)
                if len(fns) == 1:
                    self.fnspec.setdefault(fns[0], []).append(th)


# ---------------------------------------------------------------- matching

IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_'.!?]*|\d+|\S")


def toks(s):
    return IDENT.findall(s)


def same_name(a, b):
    if a == b:
        return True
    pa, pb = a.split("."), b.split(".")
    n = min(len(pa), len(pb))
    return n >= 1 and pa[-n:] == pb[-n:] and (len(pa) == 1 or len(pb) == 1 or n >= 2)


def unify(want, have, wild):
    """`have` (a theorem's PRE or POST) matches `want` (a caller's), names of `wild` matching any one token or a
    bracketed group of `want`. Returns the binding or None."""
    tw, th = toks(want), toks(have)
    env = {}

    def group(ts, i):
        if ts[i] in OPEN:
            depth, j = 0, i
            while j < len(ts):
                if ts[j] in OPEN:
                    depth += 1
                elif ts[j] in OPEN.values():
                    depth -= 1
                    if depth == 0:
                        return j + 1
                j += 1
        return i + 1

    i = j = 0
    while i < len(tw) and j < len(th):
        if th[j] in wild:
            k = group(tw, i)
            val = " ".join(tw[i:k])
            if env.setdefault(th[j], val) != val:
                return None
            i, j = k, j + 1
        elif th[j] == tw[i] or (re.match(r"[A-Za-z_]", th[j]) and same_name(th[j], tw[i])):
            i, j = i + 1, j + 1
        else:
            return None
    return env if i == len(tw) and j == len(th) else None


def explicit(th):
    out = []
    for kind, names, ty in th.binders:
        if kind == "(":
            for n in names:
                out.append((n, ty))
    return out


def all_names(th):
    return {n for kind, names, ty in th.binders if kind in "({⦃" for n in names}


# ---------------------------------------------------------------- generation

ARITH = re.compile(r"^[\w\s+*\-^().]+ (≤|<|=) [\w\s+*\-^().]+$")


def arg_for(name, ty, used):
    if ty in STD:
        used.add(STD[ty].split(".")[0])
        return STD[ty]
    if ty is None:
        return "_"
    if ARITH.match(ty) and not ty.startswith("Host"):
        return "(by omega)"
    if ty.startswith("Spec ") or "→" in ty or "∀" in ty:
        return None
    return "_"


class Gen:
    def __init__(self, idx, callees, regen):
        self.idx, self.callees, self.regen = idx, callees, regen
        self.done = {}       # fn -> theorem name usable at its address (qualified)
        self.out = []        # generated blocks
        self.report = []     # lines
        self.imports = set(["X86.Code.Placed"])

    def canonical(self, fn, pre=None, post=None):
        """A program theorem of fn matching pre/post (if given)."""
        for th in self.idx.prog.get(fn, []):
            if pre is None:
                return th, {}
            wild = all_names(th)
            e1 = unify(pre, th.pre, wild)
            if e1 is None:
                continue
            e2 = unify(post, th.post, wild)
            if e2 is None:
                continue
            if any(e1.get(k, v) != v for k, v in e2.items()):
                continue
            return th, {**e1, **e2}
        return None, None

    def visit(self, fn, depth=0, seen=None):
        seen = seen if seen is not None else set()
        if fn in seen:
            return
        seen.add(fn)
        for g in sorted(set(self.callees.get(fn, {}).get("calls", []) + self.callees.get(fn, {}).get("tails", []))):
            if g != fn and not g.startswith("ext:"):
                self.visit(g, depth + 1, seen)
        self.process(fn)

    def process(self, fn):
        specs = self.idx.fnspec.get(fn, [])
        progs = self.idx.prog.get(fn, [])
        if not specs:
            if fn in LIBC_TRAPS:
                self.report.append(f"LIBC    {fn}: a C library function (its contract at its label)")
            elif progs:
                self.report.append(f"EXISTS  {fn}: " + ", ".join(f"{t.qual} [{t.host}]" for t in progs))
            else:
                self.report.append(f"MISSING {fn}: no function-level contract, no program theorem")
            return
        sp = specs[0]
        mine = [t for t in progs if unify(sp.pre, t.pre, all_names(t)) is not None and t.module != "GEN"]
        if mine and fn not in self.regen:
            self.report.append(f"EXISTS  {fn}: {mine[0].qual} [{mine[0].host}] (contract {sp.qual})")
            return
        self.generate(fn, sp)

    def generate(self, fn, sp):
        lines = [f"GEN     {fn}: from {sp.qual} ({os.path.relpath(sp.file, X)}:{sp.line})"]
        used, hyps, params, args = set(["h"]), [], [], []
        host = sp.host
        self.imports.add(sp.module)
        ok = True
        for name, ty in explicit(sp)[1:]:
            a = self.discharge(fn, name, ty, used, lines)
            if a is None:
                hyps.append(f"({name} : {ty})")
                args.append(name)
                lines.append(f"    OPEN  {name} : {ty[:90]}  (kept as a hypothesis)")
                ok = False
            elif a == "#param":
                params.append(f"({name} : {ty})")
                args.append(name)
            else:
                args.append(a[0])
                if a[1] == "XHost":
                    host = "XHost"
        inst = "[XHostV]" if host == "XHostV" else f"[{host}]"
        if host != "XHostV":
            lines.append(f"    HOST  the generated theorem is over [{host}]: not usable in the view host")
        binders = [STD_BINDER[u] for u in ("h", "hlibc", "hsz") if u in used] + hyps + params
        tname = "prog_" + fn
        body = f"{sp.qual} (X86.Code.F.{fn}.placed h)" + "".join(f"\n      {a}" for a in args)
        opens = [o for o in sp.open_lines]
        doc = f"/-- `{fn}` in the program, from `{sp.qual}` (generated). -/"
        head = f"theorem _root_.X86.Pilot.Gen.{tname} {inst} [AllocModel]"
        block = [f"namespace {sp.ns}", ""] + opens + ["", doc, head]
        sig = " ".join(binders)
        block.append(wrap("    " + sig + " :", 4) if sig else "    :")
        block.append(f"    Spec (Host.addrOf X86.Code.F.{fn}.offset) {sp.pre} {sp.post} :=")
        block.append("\n".join(wrapl(x) for x in ("  " + body.replace("\n      ", "\n    ")).split("\n")))
        block += ["", f"end {sp.ns}", ""]
        self.out.append("\n".join(block))
        self.done[fn] = ("X86.Pilot.Gen." + tname, host)
        self.report.extend(lines)
        if not ok:
            self.report.append(f"    -> {fn}: generated with open hypotheses")

    def discharge(self, fn, name, ty, used, lines):
        if ty in STD:
            used.add(STD[ty].split(".")[0])
            return (STD[ty], None)
        body, lam = ty, []
        m = re.match(r"^∀ ([^,]+), (.*)$", ty)
        if m:
            vs = m.group(1)
            vs = vs.split(":")[0].split()
            lam, body = vs, m.group(2)
        ma = re.match(r"^Spec \(Labels\.label ([\w.]+)\) (.*)$", body)
        if ma and ma.group(1).split(".")[-1] in LABELS and not ma.group(1).startswith("X86.Code.F."):
            tgts = LABELS[ma.group(1).split(".")[-1]]
            if len(tgts) > 1:
                lines.append(f"    OPEN  {name}: label {ma.group(1)} is ambiguous ({len(tgts)} definitions)")
                return None
            tgt = next(iter(tgts))
            mf = re.fullmatch(r"X86\.Code\.F\.(\w+)\.sym", tgt)
            if mf:
                body = f"Spec (Labels.label X86.Code.F.{mf.group(1)}.sym) {ma.group(2)}"
            elif tgt.startswith('"') and tgt in SYMS:
                body = f"Spec (Labels.label X86.Code.F.{SYMS[tgt]}.sym) {ma.group(2)}"
            else:
                lines.append(f"    OPEN  {name}: label {ma.group(1)} = {tgt[:60]} (CODE=<X86/Code/F> resolves it)")
                return None
        mc = SPEC_LAB.match(body)
        if mc:
            g, pq = mc.group(1), two_args(mc.group(2))
            if not pq:
                return None
            th, env = None, None
            if g in self.done:
                gname, ghost = self.done[g]
                term = f"{gname}"
                gth = [t for t in self.idx.prog.get(g, [])]
                lines.append(f"    CALL  {name} -> {g}: generated {gname}")
                th = Thm(qual=gname, binders=self.gen_binders(g), host=ghost, module="GEN")
            else:
                th, env = self.canonical(g, *pq)
                if th is None:
                    avail = self.idx.prog.get(g, [])
                    if avail:
                        lines.append(f"    MISMATCH {name} -> {g}: wants {pq[0]} / {pq[1]}; has " +
                                     "; ".join(f"{t.qual}: {t.pre} / {t.post} [{t.host}]" for t in avail)[:400])
                    elif self.idx.fnspec.get(g):
                        lines.append(f"    MISSING {name} -> {g}: has a contract but no program theorem was made")
                    else:
                        lines.append(f"    MISSING {name} -> {g}: no program theorem")
                    return None
                self.imports.add(th.module)
                lines.append(f"    CALL  {name} -> {g}: {th.qual} [{th.host}]")
            cargs = []
            for n2, t2 in explicit(th):
                a = arg_for(n2, t2, used)
                if a is None:
                    lines.append(f"    OPEN  {g}'s {n2} : {t2[:80]}")
                    return None
                cargs.append(a)
            call = f"(Spec.at_entry (X86.Code.F.{g}.placed h) X86.Code.F.{g}.entry_at ({th.qual}" + \
                "".join(" " + a for a in cargs) + "))"
            if lam:
                call = "(fun " + " ".join("_" for _ in lam) + " => " + call + ")"
            return (call, th.host if th.host != "XHostV" else None)
        ml = SPEC_LIBC.match(body)
        if ml and not lam:
            pq = two_args(ml.group(2))
            key = (ml.group(1), pq[0], pq[1]) if pq else None
            if key in LIBC:
                used.add("hlibc")
                lines.append(f"    LIBC  {name} -> {LIBC[key]}")
                return (LIBC[key], None)
            for th in self.idx.libc.get(ml.group(1), []):
                wild = all_names(th)
                if pq and unify(pq[0], th.pre, wild) is not None and unify(pq[1], th.post, wild) is not None:
                    cargs = [arg_for(n2, t2, used) for n2, t2 in explicit(th)]
                    if None in cargs:
                        continue
                    self.imports.add(th.module)
                    lines.append(f"    LIBC  {name} -> {th.qual} [{th.host}]")
                    return ("(" + th.qual + "".join(" " + a for a in cargs) + ")", None)
            lines.append(f"    OPEN  {name}: libc contract {ml.group(1)} not in the table")
            return None
        if not ty.startswith("Spec") and "→" not in ty and "∀" not in ty and not ty.endswith("Prop") and \
                not ARITH.match(ty):
            return "#param"
        return None

    def gen_binders(self, g):
        sp = self.idx.fnspec[g][0]
        out = [("[", [], "XHostV"), ("[", [], "AllocModel")]
        out += [("(", [u], {"h": "Host.prog = X86.Code.prog", "hlibc": "Alloc.Libc",
                            "hsz": "0 < AllocModel.size"}[u]) for u in self.used_std(g)]
        for name, ty in explicit(sp)[1:]:
            if ty not in STD and not ty.startswith("Spec") and "∀" not in ty and "→" not in ty:
                out.append(("(", [name], ty))
        return out

    def used_std(self, g):
        blk = [b for b in self.out if f"Gen.prog_{g} " in b][0]
        sig = blk.split(":", 1)[0] + blk
        return [u for u in ("h", "hlibc", "hsz") if f"({u} :" in sig]


def wrapl(line):
    """Break a term line longer than 120 characters before an argument, continuing 4 deeper."""
    ind = len(line) - len(line.lstrip())
    out = []
    while len(line) > 120:
        cut = max(line.rfind(" (", 0, 118), line.rfind(" X86.", 0, 118))
        if cut <= ind + 4:
            break
        out.append(line[:cut])
        line = " " * (ind + 4) + line[cut + 1:]
        ind = ind
    out.append(line)
    return "\n".join(out)


def wrap(s, ind):
    if len(s) <= 120:
        return s
    words, lines, cur = s.split(" ("), [], ""
    parts = s.strip().split(") (")
    out, cur = [], " " * ind
    for i, p in enumerate(parts):
        piece = ("(" if i else "") + p + (")" if i < len(parts) - 1 else "")
        if len(cur) + len(piece) + 1 > 118 and cur.strip():
            out.append(cur.rstrip())
            cur = " " * ind
        cur += piece + " "
    out.append(cur.rstrip())
    return "\n".join(out)


SYMS = {}

RA = ("(Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at"
      "\n          (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) hlibc.mallocOk"
      " hlibc.posixMemalignOk))")


MCPRET = re.compile(r"\(MCPreT W S (\d+) (\d+) task ro (\S+) (\S+) R D\) \(MCPostL (\d+ \d+ \d+ \(D \+ S\) R)\)")


def mtwrap(idx, out_path, avoid=frozenset()):
    """Every task wrapper (`AutoMC*TProgram.lean`, `MCW.specT` over its task's program theorem) whose task has a
    confined contract (`SpecW`) with the same `PRE`/`POST`: its contract in the view host by `CompMT.MCW.specTW`."""
    pil = os.path.join(X, "X86", "Pilot")
    blocks, imports, rep = [], {"X86.Pilot.CompMT", "X86.Pilot.T0TaskEntries", "X86.Pilot.RustAllocNN",
                                "X86.Code.Placed"}, []
    for f in sorted(os.listdir(pil)):
        if not re.fullmatch(r"AutoMC\w*TProgram\.lean", f):
            continue
        t = strip_comments(open(os.path.join(pil, f), encoding="utf-8").read())
        for m in re.finditer(r"open X86\.Auto X86\.Auto\.(\w+) in\s*\ntheorem (\w+) \[XHost\].*?:=(.*?)(?=\n\n|\nend)",
                             t, re.S):
            ns, name, body = m.group(1), m.group(2), m.group(3)
            head = t[m.start():m.end()]
            ms = MCPRET.search(head)
            mw = re.search(r"specT \(X86\.Code\.F\.(\w+)\.placed h\)", body)
            mt = re.search(r"Spec\.at_entry \(X86\.Code\.F\.(New_call_\w+)\.placed h\)", body)
            mr = re.search(r"\(hR : (.*?)\) :", head, re.S)
            if not (ms and mw and mt and mr):
                rep.append(f"SKIP     {name} ({f}): not a task wrapper's T form")
                continue
            wrap_fn, task = mw.group(1), mt.group(1)
            es, cb, tp, tq, post = ms.group(1), ms.group(2), ms.group(3), ms.group(4), ms.group(5)
            ws = [w for w in idx.progw.get(task, []) if w.host == "XHostV" and w.module not in avoid and
                  same_name(w.pre.strip("()"), tp) and same_name(w.post.strip("()"), tq)]
            if not ws:
                have = "; ".join(f"{w.qual}: {w.pre} {w.w} {w.post}" for w in idx.progw.get(task, []))
                rep.append(f"NO-SPECW {wrap_fn} ({name}): task {task} {tp}/{tq}; confined: {have or 'none'}")
                continue
            w = ws[0]
            sp = [p for p in idx.prog.get(task, []) if same_name(p.pre.strip("()"), tp) and
                  same_name(p.post.strip("()"), tq)]
            if not sp:
                rep.append(f"NO-SPEC  {wrap_fn}: task {task}")
                continue
            imports |= {os.path.splitext(os.path.relpath(os.path.join(pil, f), X))[0].replace(os.sep, "."),
                        w.module, sp[0].module}
            tw = w.w
            hash_ = task.split("_")[-1]
            thm = f"mt_{wrap_fn}"
            rep.append(f"MTWRAP   {wrap_fn}: task {task} by {sp[0].qual} and {w.qual}")
            blocks.append(f"""open X86.Auto X86.Auto.{ns} X86.Pilot.CompMT in
/-- `{wrap_fn}` in the view host (generated from `{name}`). -/
theorem Gen.{thm} [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {{D S : Nat}} (hc : XHost0.ext (Labels.label End.dispatchLabel) = some (T0Disp.dispC D (XAll D)))
    (hS : S + 88 ≤ End.poolStackBytes) {{ro : MachineData → List (BitVec 64 × Nat)}}
    {{R : MachineData → Nat → DataMem → BitVec 64 → Prop}}
    (hR : {norm(mr.group(1))}) :
    Spec (Host.addrOf X86.Code.F.{wrap_fn}.offset)
      (MCPreTW W S {es} {cb} task ro {tp} {tw} {tq} R D) (MCPostL {post}) :=
  MCW.specTW h (X86.Code.F.{wrap_fn}.placed h) hlibc.fsKept ok hc
    (Spec.at_entry (X86.Code.F.{task}.placed h) X86.Code.F.{task}.entry_at ({sp[0].qual} h))
    (SpecW.at_entry (X86.Code.F.{task}.placed h) X86.Code.F.{task}.entry_at ({w.qual} h))
    (by
      have e := (X86.Code.F.{task}.placed h).label X86.Code.F.{task}.entry_at
      rw [Nat.add_zero] at e
      exact (congrArg PoolEnd.TaskEntry e).mpr (T0TaskEntries.taskEntry_{hash_} h))
    hS (ins := _) rfl (by decide) hR (fun _ ↦ hlibc.mallocOk)
    (fun hw ↦ by
      first
        | exact absurd hw (by decide)
        | exact {RA})
    (fun _ ↦ hlibc.posixMemalignOk)
""")
    print("\n".join(rep))
    if not blocks:
        return 0
    hdr = ["module", ""] + [f"public import {m}" for m in sorted(imports)] + [
        "", "/-!", "# `map_collect` task wrappers in the view host, by `scripts/gen_program.py mtwrap` (generated)", "",
        "Each is `CompMT.MCW.specTW` over the task's program theorems `Spec` and `SpecW`. Regenerate, do not edit.",
        "-/", "", "namespace X86.Pilot", "", "@[expose] public section", "", ""]
    text = "\n".join(hdr) + "\n".join(blocks) + "\nend\n\nend X86.Pilot\n"
    text = "\n".join(wrapl(x) for x in text.split("\n"))
    if out_path:
        open(out_path, "w", encoding="utf-8").write(text)
        print(f"wrote {out_path}")
    else:
        print(text)
    return 0


def load_syms(code_dir):
    for f in os.listdir(code_dir):
        if f.endswith(".lean"):
            m = re.search(r'def sym : String := (".*?")', open(os.path.join(code_dir, f), encoding="utf-8").read())
            if m:
                SYMS[m.group(1)] = f[:-5]


def load_callees(path):
    return json.load(open(path))


def main(argv):
    if len(argv) < 2:
        print(__doc__)
        return 2
    cmd = argv[1]
    callees_path = None
    out_path = None
    regen = set()
    rest = argv[2:]
    root = None
    i = 0
    while i < len(rest):
        a = rest[i]
        if a == "--callees":
            callees_path = rest[i + 1]
            i += 2
        elif a == "-o":
            out_path = rest[i + 1]
            i += 2
        elif a == "--regen":
            regen |= set(rest[i + 1].split(","))
            i += 2
        elif a == "--regen-all":
            regen.add("*")
            i += 1
        else:
            root = a
            i += 1
    if callees_path is None:
        callees_path = os.environ.get("CALLEES", "")
    if not callees_path or not os.path.exists(callees_path):
        print("callees.json not found: pass --callees FILE or CALLEES=FILE", file=sys.stderr)
        return 2
    callees = load_callees(callees_path)
    code_dir = os.environ.get("CODE", "")
    if code_dir and os.path.isdir(code_dir):
        load_syms(code_dir)
    idx = Index(scan())
    if cmd == "census":
        fns = sorted(callees)
        st = {"prog": 0, "fnspec_noprog": 0, "classic_only": 0, "xhost_only": 0, "none": 0}
        for f in fns:
            ps, ss = idx.prog.get(f, []), idx.fnspec.get(f, [])
            if ps:
                st["prog"] += 1
                if all(t.host != "XHostV" for t in ps):
                    st["xhost_only"] += 1
                    print(f"XHOST-ONLY {f}: " + ", ".join(t.qual for t in ps))
            elif ss:
                st["fnspec_noprog"] += 1
                print(f"GEN-READY  {f}: {ss[0].qual}")
            else:
                st["none"] += 1
        print(json.dumps(st))
        return 0
    if cmd == "mtwrap":
        return mtwrap(idx, out_path, set(os.environ.get("AVOID", "").split(",")) - {""})
    if cmd == "audit":
        g = Gen(idx, callees, set(idx.fnspec))
        for f in sorted(idx.fnspec):
            if f in callees:
                g.visit(f)
        kinds = {}
        for line in g.report:
            k = line.split()[0]
            kinds[k] = kinds.get(k, 0) + 1
        print("\n".join(l for l in g.report if not l.startswith(("EXISTS", "LIBC", "MISSING"))))
        print(json.dumps(kinds))
        return 0
    if root is None:
        print("ROOT missing", file=sys.stderr)
        return 2
    g = Gen(idx, callees, regen)
    if "*" in regen:
        g.regen = set(callees)
    g.visit(root)
    print("\n".join(g.report))
    if cmd == "gen":
        if not g.out:
            print("nothing to generate")
            return 0
        hdr = ["module", ""] + [f"public import {m}" for m in sorted(g.imports)] + [
            "", "/-!", f"# Program theorems under `{root}`, composed by `scripts/gen_program.py` (generated)", "",
            "Each theorem is its function's contract at its placement, every callee contract discharged by a program",
            "theorem at the callee's entry. Regenerate, do not edit.", "-/", "", "@[expose] public section", "", ""]
        text = "\n".join(hdr) + "\n".join(g.out) + "end\n"
        if out_path:
            open(out_path, "w", encoding="utf-8").write(text)
            print(f"wrote {out_path}")
        else:
            print(text)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))

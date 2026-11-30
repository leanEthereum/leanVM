#!/usr/bin/env python3
"""walkgen: a draft `<Name>Walks.lean` for one function of the x86 program, found by iterating `Sym.probe` with Lean.

Usage (on the build host, from formal/x86, where X86/Code/F/<Name>.lean and its olean exist):

    python3 scripts/walkgen.py New_call_40                     # writes X86/Pilot/GenNew_call_40Walks.lean
    python3 scripts/walkgen.py New_call_40 --build '/root/fvb3-b.sh {mod}'   # and builds it (the real check)
    python3 scripts/walkgen.py New_call_23 --compare X86/Pilot/ExpandWalks.lean   # leaves against hand walks
    python3 scripts/walkgen.py New_call_39 --cuts 120,200 --path-limit 64 --no-checks

Options: `--out FILE` (default X86/Pilot/Gen<Name>Walks.lean), `--prefix P` (Lean namespace suffix, default
Gen<Name>Walks), `--cuts i,j` (extra cuts), `--path-limit N` (cut joins until each walk has at most N static
paths, default 48), `--iters N` (fixed-point rounds, default 25), `--no-checks` (sym_walks only, no `w*_ok`),
`--max-term N` (largest term, in characters, a check states, default 400), `--build CMD` (`{mod}` is the module),
`--compare FILE` (probe a hand-written walks module's `sym_walk`s and print both leaf lists by start directive),
`--keep` (keep the scratch files in `.walkgen/`), `--no-unroll` (cut every loop head), `--unroll-fuel N` (directives
a path may run when testing a loop for a constant trip count, default 6000), `--lean CMD` (default `lake env lean`),
`--timeout S` (per Lean run), `--jobs N` (Lean processes at once, default 8), `--explore N` (alias rounds inside one
Lean run, default 400), `--no-propagate` (no stack pointers carried between walks), `--no-split-calls` (keep walks
that reach calls with different return addresses), `--split-rounds N` (at most N rounds of such splits, default 6),
`--quiet`, `--verbose`.

What it does:
1. Parses `X86/Code/F/<Name>.lean` (one directive per line, each with its assembly as a `-- ` comment; `jumps`):
   labels, branches, calls (external ones included), returns, `ud2`, `div`, `rep`, indirect jumps (jump tables).
   The CFG gives the loop heads (targets of DFS back edges from the entry).
2. Frame analysis: RSP and RBP offsets per directive from pushes, pops, `sub`/`add`/`lea` on RSP, `mov %rsp, %rbp`.
   An `and $-K, %rsp` frame (house style of `ExpandWalks`): the entry walk ends after the prologue (`SE`, the pushes
   and the return address, one region), the body runs on a frame region aligned to `K` (`withAlign 0 k`), and each
   restore of RSP from RBP starts an exit walk over the pushes region through RBP. Otherwise one stack region from the
   lowest RSP (a call's return slot included) to the return address, RSP at its offset in every walk. A large frame's
   stack probe (`movq %rsp, %r11; subq $N, %r11; L: subq $P, %rsp; movq $0, (%rsp); cmpq %r11, %rsp; jne L`) leaves
   RSP `N` below where it started; its loop is never a cut (the executor folds its constant trip count).
3. Walks start at the entry, each loop head, after each call, `div` and `rep`; cuts are the loop heads, the `div`s,
   the `rep`s, the frame's restores and joins chosen to keep each walk's static path count small. Each walk's start
   state is `init` with the stack (and RBP when it is a frame pointer), then a fixed point over `Sym.probe`'s output
   (one scratch file per walk, run by `lake env lean` in parallel, unchanged ones not rerun): a leaf stuck on a memory
   access through a term the state has no region for gets an alias region (`withAlias term r off`) sized from the
   accesses seen; one through a known region past its end grows it (the stack grows downwards, a red zone); one at
   a RIP-relative label gets a region at the label (`init`'s labels); an aligned vector move gets `withAlign` (the
   alias rounds run inside Lean, `WG.explore`; the stack, labels and the stack's alignment between rounds in
   Python). Registers are symbolic at every start, but for one holding the same stack address in every leaf that
   reaches the start (a frame pointer kept in a callee-saved register across calls, `(.r13, .ptr 0 72)`), found
   optimistically over all walks. Then each innermost loop with no call or division inside is tried without its cut,
   from every leaf that reaches its head:
   if every such run (its aliases explored too) ends within the fuel with few leaves, none stuck but at a `ud2` (the
   executor folded the exit test, a constant trip count), the cut goes and the walk unrolls the loop (`--no-unroll`
   keeps every cut). A symbolic count runs out of fuel, so its cut stays. Then each walk whose leaves are calls with
   different return addresses (a walk environment has one return address) is split: it keeps one call and is cut at
   each directive past which that call is out of reach but another is not (just after the branch that parts them;
   the call kept is the one needing the fewest cuts, the walks this starts split likewise; never inside an unrolled
   loop, else at the calls), and the fixed point runs again with the new walks, until no walk reaches two.
4. Emits `sym_walk`s and one decided check per walk (`wX_ok`: each leaf state's changed registers, the callee-saved
   ones kept, each write as `loadSym`, `writesWithin`, `regions`), each fact read off Lean's evaluation, and a summary
   (`.walkgen/<Name>.txt`: every walk's `Sym.probe` printout and the leaves left unexplained; at its top the cuts the
   split added, the walks still reaching several return addresses, and the regions that may overlap, which
   `Env.WF.disjoint` forbids: an alias whose term is computed from a region's pointer, the stack's included, or a
   label's address, and two aliases over one base, an unscaled register, load or variable).

Leaves left unexplained (reported, never patched over): a stuck directive with no memory access (an unsupported
instruction, an indirect jump or call through a value that is not a label: a jump table needs `withKnownTable` and a
bound), an access whose address uses an unknown register, an indexed access the executor cannot place, a walk that
fails (`none`) or times out. A pointer into the stack that differs between the leaves reaching a start (a turn's slot,
`SN k` in `PairWalks`) is aliased as a region of its own: right for the walk, but the proof wants a stack offset (one
walk per value); an alias over a stack term is flagged (NOTE) in the summary. Values from read-only tables stay loads
(`withKnownTable` is the proof's choice), bounds (`withBound`) are never added: an indexed access gets its whole
address aliased as one region, the house style for an element at a symbolic index.

Generated files are drafts: names `Gen*` never collide with hand-written ones. Never compile on the Mac: run this on
the build host. Python 3 standard library only.
"""

import argparse
import os
import re
import signal
import subprocess
import sys
import time

GPRS = ["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "rsp", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]
CALLEE = ["rbx", "rbp", "r12", "r13", "r14", "r15"]


# ---------------------------------------------------------------- parsing the code file

class Dir:
    def __init__(self, idx, lean, asm):
        self.idx = idx
        self.lean = lean
        self.asm = asm.strip()
        self.label = None
        self.mn = ""
        self.ops = []
        if lean.lstrip().startswith("@Kraken.Directive.label"):
            m = re.search(r'ConstExpr "([^"]*)"', lean)
            self.label = m.group(1) if m else self.asm.rstrip(":")
        else:
            parts = self.asm.split(None, 1)
            self.mn = parts[0] if parts else ""
            if self.mn == "rep" and len(parts) > 1:
                self.mn = "rep " + parts[1].split()[0]
                parts = [self.mn]
            self.ops = split_ops(parts[1]) if len(parts) > 1 else []
        self.addrs = extract_addrs(lean)

    def kind(self):
        mn = self.mn
        if self.label is not None:
            return "label"
        if mn.startswith("j") and mn not in ("jmp", "jmpq"):
            return "jcc"
        if mn in ("jmp", "jmpq"):
            return "ijmp" if self.ops and self.ops[0].startswith("*") else "jmp"
        if mn in ("call", "callq"):
            return "icall" if self.ops and self.ops[0].startswith("*") else "call"
        if mn in ("ret", "retq"):
            return "ret"
        if mn == "ud2":
            return "ud2"
        if re.match(r"i?div[bwlq]?$", mn):
            return "div"
        if mn.startswith("rep"):
            return "rep"
        return "op"

    def target(self):
        return self.ops[0] if self.ops else None


def split_ops(s):
    out, depth, cur = [], 0, ""
    for ch in s:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        if ch == "," and depth == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += ch
    if cur.strip():
        out.append(cur.strip())
    return out


def extract_addrs(lean):
    """The `AddrExpr.mk ...` subterms of a directive's Lean text, balanced."""
    res = []
    i = 0
    while True:
        j = lean.find("(AddrExpr.mk ", i)
        if j < 0:
            return res
        depth = 0
        for k in range(j, len(lean)):
            if lean[k] == "(":
                depth += 1
            elif lean[k] == ")":
                depth -= 1
                if depth == 0:
                    res.append(lean[j:k + 1])
                    i = k + 1
                    break
        else:
            return res


def parse_code(path):
    dirs = []
    jumps = []
    with open(path) as f:
        lines = f.read().split("\n")
    for ln in lines:
        if ln.startswith("  @Kraken.Directive."):
            if "  -- " in ln:
                lean, asm = ln.split("  -- ", 1)
            else:
                lean, asm = ln, ""
            dirs.append(Dir(len(dirs), lean.rstrip().rstrip(","), asm))
        m = re.match(r"def jumps : List \(Nat × Nat\) := \[(.*)\]", ln)
        if m:
            jumps = [(int(a), int(b)) for a, b in re.findall(r"\((\d+), (\d+)\)", m.group(1))]
    return dirs, dict(jumps)


# ---------------------------------------------------------------- memory access widths

def mem_width(d):
    mn, ops = d.mn, d.ops
    if not d.addrs or mn.startswith("lea") or "nop" in mn or mn.startswith("."):
        return None
    regs = " ".join(ops)
    fixed = {"vmovq": 8, "vpextrq": 8, "vmovsd": 8, "vbroadcastsd": 8, "vpbroadcastq": 8, "vmovd": 4,
             "vpbroadcastd": 4, "vpbroadcastw": 2, "vpbroadcastb": 1, "vbroadcasti128": 16, "vbroadcastf128": 16,
             "vinserti128": 16, "vinsertf128": 16, "vextracti128": 16, "vextractf128": 16, "vmovlhps": 8,
             "movbel": 4, "movbeq": 8, "movabsq": 8}
    if mn in fixed:
        return fixed[mn]
    if mn.startswith("vpmov"):
        big = "%ymm" in regs
        per = {"bq": 4, "bd": 8, "bw": 16, "wd": 16, "wq": 8, "dq": 16}.get(mn[-2:], 8)
        return per if big else per // 2
    if mn.startswith("v"):
        return 32 if "%ymm" in regs else 16
    m = re.match(r"mov([sz])([bwl])([wlq])$", mn)
    if m:
        return {"b": 1, "w": 2, "l": 4}[m.group(2)]
    if mn.startswith("set"):
        return 1
    if mn in ("callq", "jmpq", "pushq", "popq", "call", "jmp"):
        return 8
    if mn and mn[-1] in "qlwb":
        return {"q": 8, "l": 4, "w": 2, "b": 1}[mn[-1]]
    return 8


def aligned_move(d):
    return d.mn in ("vmovdqa", "vmovaps", "vmovapd", "movdqa", "movaps", "movapd", "vmovdqa64", "vmovntdq")


# ---------------------------------------------------------------- CFG

class Func:
    def __init__(self, name, dirs, jumps):
        self.name = name
        self.dirs = dirs
        self.jumps = jumps
        self.labels = {d.label: d.idx for d in dirs if d.label is not None}
        self.n = len(dirs)
        self.problems = []

    def succs(self, i):
        """CFG successors of directive `i` (a call falls through; jumps out of the function have none)."""
        d = self.dirs[i]
        k = d.kind()
        nxt = [i + 1] if i + 1 < self.n else []
        if k == "jcc":
            t = self.jumps.get(i, self.labels.get(d.target()))
            return ([t] if t is not None else []) + nxt
        if k == "jmp":
            t = self.jumps.get(i, self.labels.get(d.target()))
            return [t] if t is not None else []
        if k in ("ret", "ud2", "ijmp"):
            return []
        return nxt

    def loop_heads(self):
        heads, color = set(), {}
        self.back = {}
        stack = [(0, iter(self.succs(0)))]
        color[0] = 1
        while stack:
            node, it = stack[-1]
            nxt = next(it, None)
            if nxt is None:
                color[node] = 2
                stack.pop()
                continue
            c = color.get(nxt, 0)
            if c == 1:
                heads.add(nxt)
                self.back.setdefault(nxt, set()).add(node)
            elif c == 0:
                color[nxt] = 1
                stack.append((nxt, iter(self.succs(nxt))))
        self.reach = set(color)
        return heads


# ---------------------------------------------------------------- frame analysis

def imm(s):
    s = s.strip()
    if not s.startswith("$"):
        return None
    try:
        return int(s[1:], 0)
    except ValueError:
        return None


def disp_of(op, reg):
    m = re.match(r"^(-?\d*)\(%" + reg + r"\)$", op)
    if not m:
        return None
    return int(m.group(1)) if m.group(1) not in ("", "-") else 0


def frame_step(d, st):
    """(rsp, rbp) after directive `d`; each `None` or `(mode, off)`, mode 'E' (from the entry RSP) or 'A' (from the
    aligned base). Returns the new pair and an error string or None."""
    rsp, rbp = st
    mn, ops = d.mn, d.ops
    add = lambda v, k: (v[0], v[1] + k if v[1] is not None else None) if v is not None else None
    dst = ops[-1] if ops else ""
    if mn.startswith(("cmp", "test")):
        return (rsp, rbp), None
    if mn == "pushq":
        return (add(rsp, -8), rbp), None
    if mn == "popq":
        nb = None if dst == "%rbp" else rbp
        return (add(rsp, 8), nb), None
    if dst == "%rsp":
        if mn in ("subq", "addq") and imm(ops[0]) is not None:
            k = imm(ops[0])
            return (add(rsp, -k if mn == "subq" else k), rbp), None
        if mn == "andq" and imm(ops[0]) is not None:
            return (("A", 0), rbp), None
        if mn == "leaq":
            k = disp_of(ops[0], "rsp")
            if k is not None:
                return (add(rsp, k), rbp), None
            k = disp_of(ops[0], "rbp")
            if k is not None:
                return (add(rbp, k), rbp), None
        if mn == "movq" and ops[0] == "%rbp":
            return (rbp, rbp), None
        return (None, rbp), "RSP written by `%s`" % d.asm
    if dst == "%rbp":
        if mn == "movq" and ops[0] == "%rsp":
            return (rsp, rsp), None
        if mn == "leaq":
            k = disp_of(ops[0], "rsp")
            if k is not None:
                return (rsp, add(rsp, k)), None
        return (rsp, None), None
    return (rsp, rbp), None


def stack_probes(fn):
    """The stack probes of a large frame (`movq %rsp, %r11; subq $N, %r11; L: subq $P, %rsp; movq $0, (%rsp);
    cmpq %r11, %rsp; jne L`): {the `jne`'s index: (the `movq`'s index, N, L's index)}."""
    pr = {}
    ds = fn.dirs
    for i in range(fn.n - 6):
        if not (ds[i].mn == "movq" and ds[i].ops == ["%rsp", "%r11"]):
            continue
        n = imm(ds[i + 1].ops[0]) if ds[i + 1].mn == "subq" and ds[i + 1].ops[-1:] == ["%r11"] else None
        h, b = ds[i + 2], ds[i + 3:i + 7]
        if n is None or h.label is None or n <= 0:
            continue
        if (b[0].mn == "subq" and b[0].ops[-1:] == ["%rsp"] and imm(b[0].ops[0]) and n % imm(b[0].ops[0]) == 0
                and b[1].mn == "movq" and b[1].ops == ["$0", "(%rsp)"] and b[2].mn == "cmpq"
                and b[2].ops == ["%r11", "%rsp"] and b[3].mn == "jne" and b[3].target() == h.label):
            pr[i + 6] = (i, n, i + 2)
    return pr


def frame_analysis(fn):
    """Each directive's (rsp, rbp) before it runs. RSP inside a stack probe's loop is unknown (an offset `None`);
    the loop's exit has it `N` below where the probe started."""
    probes = stack_probes(fn)
    at = {0: (("E", 0), None)}
    work = [0]
    while work:
        i = work.pop()
        d = fn.dirs[i]
        st, err = frame_step(d, at[i])
        if err:
            fn.problems.append("directive %d: %s" % (i, err))
        if d.kind() == "label":
            st = at[i]
        for j in fn.succs(i):
            sj = st
            if i in probes and j == i + 1:
                m, n, _ = probes[i]
                r0 = at.get(m, (None, None))[0]
                sj = ((r0[0], r0[1] - n) if r0 is not None and r0[1] is not None else None, st[1])
            if j not in at:
                at[j] = sj
                work.append(j)
            elif at[j] != sj:
                if not (at[j][0] == sj[0] or (at[j][0] is not None and sj[0] is not None
                                              and at[j][0][0] == sj[0][0])):
                    fn.problems.append("directive %d: RSP %s and %s meet" % (j, at[j], sj))
                else:
                    nw = (at[j][0] if at[j][0] == sj[0] else (at[j][0][0], None),
                          at[j][1] if at[j][1] == sj[1] else None)
                    if nw[0] != at[j][0]:
                        work.append(j)
                    at[j] = nw
    return at


# ---------------------------------------------------------------- walk plan

class Walk:
    def __init__(self, name, start, mode):
        self.name = name
        self.start = start
        self.mode = mode              # 'E' or 'A': which stack region the walk runs on
        self.known = []               # [(reg, (r, off))]
        self.aliases = []             # [dict(term, lo, hi, align)]: region 1 + index
        self.lab = []                 # [dict(label, lo, hi)]
        self.stack_align = False
        self.leaves = None
        self.states = None
        self.text = ""
        self.unexplained = []
        self.notes = []
        self.checks = []
        self.exit = False
        self.prop = {}


def plan(fn, extra_cuts, path_limit):
    heads = fn.loop_heads()
    at = frame_analysis(fn)
    reach = sorted(fn.reach)
    aligned = any(at[i][0] is not None and at[i][0][0] == "A" for i in reach)
    # a stack probe's loop has a constant trip count: never a cut, its walk runs it through
    probe_heads = {h for (_, _, h) in stack_probes(fn).values()}
    starts, cuts = {0}, (set(heads) - probe_heads) | set(extra_cuts)
    for i in reach:
        k = fn.dirs[i].kind()
        if k in ("call", "icall") and i + 1 < fn.n:
            starts.add(i + 1)
        if k in ("div", "rep"):
            cuts.add(i)
            if i + 1 < fn.n:
                starts.add(i + 1)
    restores = []
    if aligned:
        # the prologue's end: the first directive in 'A' mode whose predecessor changed RSP
        for i in reach:
            rsp = at[i][0]
            if rsp is not None and rsp[0] == "A" and i > 0 and fn.dirs[i - 1].ops[-1:] == ["%rsp"]:
                if not (fn.dirs[i].ops[-1:] == ["%rsp"]):
                    cuts.add(i)
                    break
        for i in reach:
            d = fn.dirs[i]
            if d.ops[-1:] == ["%rsp"] and at[i][0] is not None and at[i][0][0] == "A":
                nxt = frame_step(d, at[i])[0][0]
                if nxt is not None and nxt[0] == "E":
                    restores.append(i)
                    cuts.add(i)
    starts |= cuts
    starts = {s for s in starts if s in fn.reach and fn.dirs[s].kind() not in ("div", "rep")}
    # joins: keep each walk's static path count at most path_limit
    changed = True
    while changed:
        changed = False
        for s in sorted(starts):
            cnt, into = path_counts(fn, s, cuts)
            if cnt > path_limit:
                cand = [(v, j) for j, v in into.items() if j != s and len(preds_in(fn, j)) >= 2 and j not in cuts]
                if not cand:
                    continue
                v, j = max(cand)
                cuts.add(j)
                starts.add(j)
                changed = True
                break
    return heads, at, aligned, sorted(starts), sorted(cuts), restores


_preds = {}


def preds_in(fn, j):
    if not _preds:
        for i in fn.reach:
            for t in fn.succs(i):
                _preds.setdefault(t, set()).add(i)
    return _preds.get(j, set())


def path_counts(fn, s, cuts):
    """Static paths from `s` to its leaves, and the number of paths reaching each directive."""
    order, seen = [], set()

    def visit(u):
        stack = [(u, iter(succ_walk(fn, u, cuts, u == s)))]
        seen.add(u)
        while stack:
            node, it = stack[-1]
            v = next(it, None)
            if v is None:
                order.append(node)
                stack.pop()
            elif v not in seen:
                seen.add(v)
                stack.append((v, iter(succ_walk(fn, v, cuts, False))))
    visit(s)
    order.reverse()
    into = {s: 1}
    leaves = 0
    for u in order:
        su = succ_walk(fn, u, cuts, u == s)
        if not su:
            leaves += into.get(u, 0)
        for v in su:
            into[v] = into.get(v, 0) + into.get(u, 0)
    for u in order:
        if u in cuts and u != s:
            leaves += 0
    return leaves, into


def succ_walk(fn, u, cuts, first):
    if u in cuts and not first:
        return []
    k = fn.dirs[u].kind()
    if k in ("call", "icall"):
        return []
    return fn.succs(u)


# ---------------------------------------------------------------- one return address per walk

def call_dirs(w):
    """The call directives `w`'s call leaves stop at (each returns to the directive after it)."""
    return sorted({int(lf["stop"].split()[1]) - 1 for lf in (w.leaves or []) if lf["stop"].startswith("call ")})


def walk_graph(fn, s, cuts):
    """The successors of walk `s`'s start, and of each directive it runs through after it (a cut, a call, a return
    end it)."""
    first = succ_walk(fn, s, cuts, True)
    succ, work = {}, list(first)
    while work:
        u = work.pop()
        if u not in succ:
            succ[u] = succ_walk(fn, u, cuts, False)
            work.extend(succ[u])
    return first, succ


def call_reach(fn, s, first, succ, R, cuts):
    """The calls of `R` each directive of the walk reaches, and those its start reaches."""
    rc = {u: ({u} & R if u not in cuts else set()) for u in succ}
    changed = True
    while changed:
        changed = False
        for u, vs in succ.items():
            new = rc[u].union(*(rc[v] for v in vs))
            if new != rc[u]:
                rc[u], changed = new, True
    top = set().union(*(rc[v] for v in first)) | ({s} & R if fn.dirs[s].kind() in ("call", "icall") else set())
    return rc, top


def plan_split(fn, s, R, cuts, forbid, exhaustive=True, depth=0):
    """Cuts after which walk `s` and the walks they start each reach at most one of the calls `R`: keep one call `c`
    in the walk, cut at each directive past which `c` is out of reach but another call is not (just after the branch
    that parts them). The call kept is the one needing the fewest cuts in all, the walks below choosing greedily; a
    cut in `forbid` (inside an unrolled loop, RSP unknown) rules a choice out, and if every choice is ruled out the
    cuts are at the calls but one."""
    first, succ = walk_graph(fn, s, cuts)
    rc, top = call_reach(fn, s, first, succ, R, cuts)
    R = R & top
    if len(R) <= 1:
        return set()
    edges = [(None, v) for v in first] + [(u, v) for u, vs in succ.items() for v in vs]
    best = None
    for c in sorted(R):
        F = {v for u, v in edges if c in (top if u is None else rc[u]) and rc[v] and c not in rc[v]}
        if not F or F & forbid:
            continue
        if best is not None and not exhaustive and len(F) >= len(best):
            continue
        new = set(F)
        if exhaustive and depth < 12:
            for v in sorted(F):
                new |= plan_split(fn, v, rc[v], cuts | new, forbid, False, depth + 1)
        if best is None or len(new) < len(best):
            best = new
    if best is None:
        return set(sorted(R)[1:])
    if not exhaustive and depth < 12:
        for v in sorted(best):
            best = best | plan_split(fn, v, R, cuts | best, forbid, False, depth + 1)
    return best


def split_forbid(fn, cuts, at):
    """Where a new cut must not go: inside a loop a walk unrolls, at a directive whose RSP is unknown, a `div`, a
    `rep`."""
    bad = set()
    for h in fn.back:
        if h not in cuts:
            bad |= loop_body(fn, h)
    for i in fn.reach:
        rsp = at[i][0]
        if rsp is None or rsp[1] is None or fn.dirs[i].kind() in ("div", "rep"):
            bad.add(i)
    return bad


def split_calls(fn, walks, cuts, at):
    """New cuts for the walks reaching calls with different return addresses (a walk environment has one)."""
    cs, new = set(cuts), set()
    forbid = split_forbid(fn, cs, at)
    for w in walks:
        R = set(call_dirs(w))
        if len(R) > 1:
            add = plan_split(fn, w.start, R, cs, forbid)
            new |= add
            cs |= add
    return sorted(new)


def several_rets(walks):
    return [(w.name, [c + 1 for c in call_dirs(w)]) for w in walks if len(call_dirs(w)) > 1]


# ---------------------------------------------------------------- regions that may overlap

def term_tree(s):
    """A shortened `Sym` term as nested lists: `.bin .add .W64 (.reg .rdi) (.lit 8)` is
    `['.bin', '.add', '.W64', ['.reg', '.rdi'], ['.lit', '8']]`."""
    toks = re.findall(r'\(|\)|"[^"]*"|[^\s()]+', s)

    def seq(i):
        out = []
        while i < len(toks) and toks[i] != ")":
            if toks[i] == "(":
                sub, i = seq(i + 1)
                out.append(sub)
            else:
                out.append(toks[i])
            i += 1
        return out, i
    return seq(0)[0]


def tree_str(t):
    return " ".join(("(%s)" % tree_str(x)) if isinstance(x, list) else x for x in t)


def tree_ptrs(t):
    """The regions (`.ptr r o`) and labels (`.label "l"`) a term's value is computed from."""
    if not isinstance(t, list) or not t:
        return
    if t[0] == ".ptr" and len(t) > 1:
        yield ("r", int(t[1]))
    if t[0] == ".label" and len(t) > 1:
        yield ("l", t[1].strip('"'))
    for x in t[1:]:
        yield from tree_ptrs(x)


def summands(t):
    if isinstance(t, list) and t[:3] == [".bin", ".add", ".W64"] and len(t) == 5:
        return summands(t[3]) + summands(t[4])
    return [t if isinstance(t, list) else [t]]


def overlaps_of(w):
    """Why `w`'s regions may overlap (`Env.WF.disjoint` then fails): an alias whose term is computed from a region's
    pointer or a label's address lies inside that region; two aliases whose one unscaled register, load or variable
    is the same (`p` and `p + 8 i`) may be one object."""
    out = []
    nb = 1 + len(w.lab)
    labs = {l["label"]: 1 + k for k, l in enumerate(w.lab)}
    trees = [term_tree(short(a["term"])) for a in w.aliases]
    for k, t in enumerate(trees):
        for kind, x in sorted(set(tree_ptrs(t))):
            r = x if kind == "r" else labs.get(x)
            if r is None:
                continue
            out.append("region %d (`%s`) lies inside region %d%s" % (nb + k, tree_str(t), r,
                                                                     " (the stack)" if r == 0 else " (a label)"))
    bases = [{tree_str(x) for x in summands(t) if x and x[0] in (".reg", ".load", ".var", ".label")} for t in trees]
    for k in range(len(trees)):
        for j in range(k):
            if len(bases[k]) == 1 and bases[j] == bases[k]:
                out.append("regions %d and %d (`%s`, `%s`) may overlap: both are `%s` plus an offset" % (
                    nb + j, nb + k, tree_str(trees[j]), tree_str(trees[k]), min(bases[k])))
    return out


# ---------------------------------------------------------------- Lean text

PREFIXES = ["X86.Sym.", "X86.BinOp.", "X86.UnOp.", "X86.CmpOp.", "X86.SBool.", "X86.VSym.", "X86.VBin.", "X86.VUn.",
            "X86.TernOp.", "Width.", "Reg64.", "RegMm.", "AvxWidth.", "X86.Width.", "X86.Reg64."]


def short(t):
    names = "Sym|BinOp|UnOp|CmpOp|SBool|VSym|VBin|VUn|TernOp|Width|Reg64|RegMm|AvxWidth"
    t = re.sub(r"(?<![A-Za-z0-9_.])(X86\.)?(" + names + r")\.", ".", t)
    t = re.sub(r"\((\.[A-Za-z0-9_]+)\)", r"\1", t)
    return t


def wrap(s, indent, width=118):
    """Break a Lean term at spaces outside string literals so that each line has at most `width` characters."""
    out, cur = [], ""
    for tok in re.findall(r'"[^"]*"|[^\s"]+', s):
        if cur.strip() and len(cur) + 1 + len(tok) > width:
            out.append(cur.rstrip())
            cur = " " * indent + tok
        else:
            cur = (cur + " " + tok) if cur.strip() else (cur + tok)
    if cur.strip():
        out.append(cur.rstrip())
    return "\n".join(out)


def base_expr(fn, w, ctx):
    """The start state without its aliases: the stack, registers known, labels' regions (1, 2, ...)."""
    regs = [ctx["F"] if w.mode == "A" else ctx["P"]] + [l["hi"] for l in w.lab]
    known = ", ".join("(.%s, .ptr %d %d)" % (q, r, o) for q, (r, o) in w.known)
    labs = ", ".join('("%s", %d)' % (l["label"], 1 + k) for k, l in enumerate(w.lab))
    e = "init [%s] [%s]" % (", ".join(map(str, regs)), known)
    if labs:
        e = "init [%s] [%s] [%s]" % (", ".join(map(str, regs)), known, labs)
    if w.mode == "A":
        e = "(%s).withAlign 0 %d" % (e, ctx["align"])
    elif w.stack_align:
        e = "(%s).withAlign 0 4" % e
    return e


def state_expr(fn, w, ctx):
    """The start state: `base_expr`, its regions extended by the aliases', then each alias (and alignment)."""
    e = base_expr(fn, w, ctx)
    if not w.aliases:
        return e
    nb = 1 + len(w.lab)
    sizes = [a["hi"] - min(a["lo"], 0) for a in w.aliases]
    regs = [ctx["F"] if w.mode == "A" else ctx["P"]] + [l["hi"] for l in w.lab] + sizes
    e = e.replace("init [%s]" % ", ".join(map(str, regs[:nb])), "init [%s]" % ", ".join(map(str, regs)), 1)
    for k, a in enumerate(w.aliases):
        e = "(%s).withAlias (%s) %d %d" % (e, short(a["term"]), nb + k, -min(a["lo"], 0))
        if a.get("align"):
            e = "(%s).withAlign %d %d" % (e, nb + k, a["align"])
    return e


def als_expr(w):
    return "[" + ", ".join("⟨%s, %d, %d, %d⟩" % (short(a["term"]), a["lo"], a["hi"], a.get("align") or 0)
                           for a in w.aliases) + "]"


LEAN_HELPERS = r'''
namespace WG
def pp {α} [Repr α] (x : α) : String := (repr x).pretty 1000000
def split : Sym → Sym × Int
  | .bin .add .W64 y (.lit c) => (y, litInt c)
  | x => (x, 0)
def stopStr : Stop → String
  | .at j => s!"at {j}" | .call l j => s!"call {j} {l}" | .ret a => s!"ret @@ {pp a}"
  | .out l => s!"out {l}" | .stuck j => s!"stuck {j}"
def acc (S : SState) (i : Nat) (a : AddrExpr) (n : Nat) : String :=
  match S.addr a with
  | none => s!"@ACC {i} {n} noaddr"
  | some x =>
    let (y, c) := split x
    let bp := match S.basePtr y with | some (r, o) => s!"{r} {o}" | none => "none"
    s!"@ACC {i} {n} {(S.access x n).isSome} {S.aligned x n} {c} {bp} @@ {pp y}"
def report (mem : List (Nat × AddrExpr × Nat × Bool)) (r : Option (List Leaf)) : String :=
  match r with
  | none => "@FAIL"
  | some lfs =>
    let states := lfs.foldl (fun acc lf => if acc.contains lf.S then acc else acc ++ [lf.S]) ([] : List SState)
    let leafs := (List.range lfs.length).zip lfs |>.map fun (k, lf) =>
      let base := s!"@LEAF {k} {states.idxOf lf.S} {lf.conds.length} {stopStr lf.stop}"
      match lf.stop with
      | .stuck i => base ++ "\n" ++ "\n".intercalate ((mem.filter (·.1 == i)).map fun (_, a, n, _) =>
          acc lf.S i a n)
      | _ => base
    let sts := (List.range states.length).zip states |>.map fun (j, S) =>
      let rs := gprs.map fun q => match S.reg q with
        | some s => if s == .reg q then s!"@KEEP {j} {pp q}" else s!"@REG {j} {pp q} @@ {pp s}"
        | none => s!"@REG {j} {pp q} none"
      let ws := S.mem.map fun w => s!"@WRITE {j} {w.r} {w.off} {w.n} @@ {pp (loadSym S.mem w.r w.off w.n)}"
      s!"@STATE {j} {S.regions}\n" ++ "\n".intercalate (rs ++ ws)
    "\n".intercalate (leafs ++ sts)
structure Al where
  term : Sym
  lo : Int
  hi : Int
  align : Nat
  deriving DecidableEq
def Al.off (a : Al) : Int := if a.lo < 0 then -a.lo else 0
def Al.size (a : Al) : Nat := (a.hi + a.off).toNat
def mk (base : SState) (als : List Al) : SState :=
  let nb := base.regions.length
  let S := { base with regions := base.regions ++ als.map Al.size }
  ((List.range als.length).zip als).foldl (fun S (k, a) =>
    let S := S.withAlias a.term (nb + k) a.off
    if a.align > 0 then S.withAlign (nb + k) a.align else S) S
def ext (a : Al) (rel : Int) (n : Nat) : Al := { a with lo := min a.lo rel, hi := max a.hi (rel + n) }
def lg : Nat → Nat
  | 16 => 4 | 32 => 5 | 64 => 6 | _ => 3
/-- One stuck access's fix: a new alias for a term without a region, a known alias grown, an alignment. -/
def fixOne (nb : Nat) (S : SState) (als : List Al) (a : AddrExpr) (n : Nat) (am : Bool) : List Al :=
  match S.addr a with
  | none => als
  | some x =>
    let (y, c) := split x
    match S.basePtr y with
    | none =>
      match y with
      | .label _ => als
      | _ => if als.any (·.term == y) then als else als ++ [⟨y, min c 0, max (c + n) n, 0⟩]
    | some (r, o) =>
      if r < nb then als else
      match als[r - nb]? with
      | none => als
      | some al =>
        if (S.access x n).isSome then
          if am && !(S.aligned x n) && al.align < lg n then als.set (r - nb) { al with align := lg n } else als
        else als.set (r - nb) (ext al (o - al.off + c) n)
/-- Fix every stuck leaf's access until none changes, at most `k` rounds. -/
def explore (mem : List (Nat × AddrExpr × Nat × Bool)) (cuts : List Nat) (i : Nat) (base : SState) (fuel : Nat) :
    Nat → List Al → List Al
  | 0, als => als
  | k + 1, als =>
    match run code jumps cuts i (mk base als) fuel with
    | none => als
    | some lfs =>
      let als' := lfs.foldl (fun als lf => match lf.stop with
        | .stuck j => (mem.filter (·.1 == j)).foldl (fun als (_, a, n, am) =>
            fixOne base.regions.length lf.S als a n am) als
        | _ => als) als
      if als' == als then als else explore mem cuts i base fuel k als'
def alsStr (als : List Al) : String :=
  "\n".intercalate (als.map fun a => s!"@ALIAS {a.lo} {a.hi} {a.align} @@ {pp a.term}")
/-- From each leaf at the head `h`, the walk on without the cut (its aliases explored, at most `k` rounds): `ok` when it
ends within `fuel` directives a path, few leaves, none stuck but at a `ud2` of `ud`. -/
def unroll (mem : List (Nat × AddrExpr × Nat × Bool)) (ud : List Nat) (r : Option (List Leaf)) (h : Nat)
    (cuts : List Nat) (fuel k : Nat) : String :=
  match r with
  | none => "none"
  | some lfs =>
    let outs := (lfs.filter fun lf => lf.stop == .at h).map fun lf =>
      let als := explore mem cuts h lf.S fuel k []
      match run code jumps cuts h (mk lf.S als) fuel with
      | none => "fail"
      | some l2 => if l2.length > 256 then "many" else
        if l2.any (fun l => match l.stop with | .stuck j => !(ud.contains j) | _ => false) then "stuck" else "ok"
    " ".intercalate outs
end WG
'''


def scratch_header(name, extra_import=None):
    imp = "import X86.Spec.Kit\nimport X86.Code.F.%s\n" % name
    if extra_import:
        imp += "import %s\n" % extra_import
    return imp + "open X86 X86.Sym X86.Code.F.%s\n" % name + LEAN_HELPERS


def mem_table(fn, idxs):
    rows = []
    for i in sorted(idxs):
        d = fn.dirs[i]
        n = mem_width(d)
        if n is None:
            continue
        for a in d.addrs:
            rows.append("(%d, %s, %d, %s)" % (i, a, n, "true" if aligned_move(d) else "false"))
    return "def wgMem : List (Nat × AddrExpr × Nat × Bool) := [\n  " + ",\n  ".join(rows) + "]\n"


# ---------------------------------------------------------------- running Lean

def run_lean(args, path, timeout=900):
    t = time.time()
    # its own process group: a timeout kills `lean` too, not only `lake env`
    p = subprocess.Popen(args.lean.split() + [path], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                         cwd=args.root, start_new_session=True)
    try:
        so, se = p.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        p.communicate()
        return None, "timeout after %ds" % timeout
    out = so + se
    if args.verbose:
        print("  lean %s: %.1fs" % (os.path.basename(path), time.time() - t), file=sys.stderr)
    return out, None


def parse_report(txt):
    """Blocks `@WALK name` ... into {name: (leaves, states)}."""
    res, cur = {}, None
    for ln in txt.split("\n"):
        if ln.startswith("@WALK "):
            cur = ln.split()[1]
            res[cur] = {"leaves": [], "states": {}, "fail": False}
            continue
        if cur is None:
            continue
        r = res[cur]
        if ln.startswith("@FAIL"):
            r["fail"] = True
        elif ln.startswith("@TIMEOUT"):
            r["fail"] = ln[1:]
        elif ln.startswith("@ALIAS "):
            head, _, term = ln.partition(" @@ ")
            p = head.split()
            r.setdefault("aliases", []).append({"term": term, "lo": int(p[1]), "hi": int(p[2]), "align": int(p[3])})
        elif ln.startswith("@LEAF "):
            p = ln.split(None, 4)
            lf = {"k": int(p[1]), "state": int(p[2]), "nconds": int(p[3]), "stop": p[4], "acc": []}
            r["leaves"].append(lf)
        elif ln.startswith("@ACC "):
            head, _, term = ln.partition(" @@ ")
            p = head.split()
            if p[3] == "noaddr":
                r["leaves"][-1]["acc"].append({"i": int(p[1]), "n": int(p[2]), "noaddr": True})
            else:
                bp = None if p[6] == "none" else (int(p[6]), int(p[7]))
                r["leaves"][-1]["acc"].append({"i": int(p[1]), "n": int(p[2]), "ok": p[3] == "true",
                                               "aligned": p[4] == "true", "c": int(p[5]), "bp": bp, "term": term,
                                               "noaddr": False})
        elif ln.startswith("@STATE "):
            j = int(ln.split()[1])
            regs = ln.split(None, 2)[2]
            r["states"][j] = {"regions": regs, "regs": {}, "keep": [], "writes": []}
        elif ln.startswith("@REG "):
            head, _, term = ln.partition(" @@ ")
            p = head.split()
            q = p[2].replace("Reg64.", "")
            r["states"][int(p[1])]["regs"][q] = term if term else None
        elif ln.startswith("@KEEP "):
            p = ln.split()
            r["states"][int(p[1])]["keep"].append(p[2].replace("Reg64.", ""))
        elif ln.startswith("@WRITE "):
            head, _, term = ln.partition(" @@ ")
            p = head.split()
            r["states"][int(p[1])]["writes"].append((int(p[2]), int(p[3]), int(p[4]), term))
    return res


# ---------------------------------------------------------------- the fixed point

def walk_src(args, fn, w, cuts, ctx, memtab):
    cl = ", ".join(map(str, cuts))
    src = scratch_header(fn.name) + memtab
    src += "def wgB : SState := %s\n" % base_expr(fn, w, ctx)
    src += "def wgA0 : List WG.Al := %s\n" % als_expr(w)
    src += "#eval show IO Unit from do\n"
    src += "  let als := WG.explore wgMem [%s] %d wgB 100000 %d wgA0\n" % (cl, w.start, args.explore)
    src += "  let r := run code jumps [%s] %d (WG.mk wgB als)\n" % (cl, w.start)
    src += '  IO.println ("@WALK %s\\n" ++ WG.alsStr als)\n' % w.name
    src += "  IO.println (WG.report wgMem r)\n"
    src += '  IO.println ("@PROBE %s\\n" ++ Sym.probe r)\n' % w.name
    return src


_cache = {}


def run_walks(args, fn, walks, cuts, ctx):
    """Each walk's scratch file run by Lean, in parallel; unchanged files reuse their last output."""
    import concurrent.futures
    memtab = mem_table(fn, [i for i in fn.reach if fn.dirs[i].addrs])
    jobs = {}
    for w in walks:
        src = walk_src(args, fn, w, cuts, ctx, memtab)
        if _cache.get(w.name, (None,))[0] == src:
            continue
        path = os.path.join(args.root, ".walkgen", "Probe_%s_%s.lean" % (fn.name, w.name))
        with open(path, "w") as f:
            f.write(src)
        jobs[w.name] = (src, path)
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as ex:
        futs = {name: ex.submit(run_lean, args, path, args.timeout) for name, (src, path) in jobs.items()}
        for name, fu in futs.items():
            out, err = fu.result()
            _cache[name] = (jobs[name][0], out if not err else "@WALK %s\n@TIMEOUT %s" % (name, err))
            if not args.keep:
                try:
                    os.remove(jobs[name][1])
                except OSError:
                    pass
    return "\n".join(_cache[w.name][1] for w in walks)


def loop_body(fn, h):
    """The natural loops of `h`'s back edges: the directives that reach a back edge's source without passing `h`."""
    body, work = {h}, list(fn.back.get(h, ()))
    while work:
        u = work.pop()
        if u in body:
            continue
        body.add(u)
        work.extend(preds_in(fn, u))
    return body


def reaches(fn, a, b):
    seen, work = set(), [a]
    while work:
        u = work.pop()
        if u == b:
            return True
        if u in seen:
            continue
        seen.add(u)
        work.extend(fn.succs(u))
    return False


def simple_loop(fn, h, cuts):
    """A loop with no call, division, `rep` or other cut inside: one walk can unroll it if its count is constant."""
    body = loop_body(fn, h)
    return all(fn.dirs[u].kind() not in ("call", "icall", "div", "rep") and (u == h or u not in cuts) for u in body)


def unroll_test(args, fn, walks, cuts, heads, ctx, path):
    """The loop heads every walk reaching them unrolls through (a constant trip count): no cut needed."""
    src = scratch_header(fn.name) + mem_table(fn, [i for i in fn.reach if fn.dirs[i].addrs])
    ud = ", ".join(str(i) for i in fn.reach if fn.dirs[i].kind() == "ud2")
    cl = ", ".join(map(str, cuts))
    tests = 0
    for w in walks:
        src += "def %s_S : SState := %s\n" % (w.name, state_expr(fn, w, ctx))
        for h in heads:
            if h == w.start or not any(lf["stop"] == "at %d" % h for lf in (w.leaves or [])):
                continue
            c2 = ", ".join(str(c) for c in cuts if c != h)
            src += ('#eval IO.println ("@UNROLL %s %d " ++ WG.unroll wgMem [%s] (run code jumps [%s] %d %s_S) %d [%s] '
                    '%d 30)\n' % (w.name, h, ud, cl, w.start, w.name, h, c2, args.unroll_fuel))
            tests += 1
    if not tests:
        return set()
    with open(path, "w") as f:
        f.write(src)
    out, err = run_lean(args, path, timeout=args.timeout)
    if err:
        print("unroll test: " + err, file=sys.stderr)
        return set()
    res = {}
    for ln in out.split("\n"):
        if ln.startswith("@UNROLL "):
            p = ln.split()
            res.setdefault(int(p[2]), []).extend(p[3:] or ["none"])
    if args.verbose:
        print("unroll tests: %s" % res, file=sys.stderr)
    return {h for h, rs in res.items() if rs and all(x == "ok" for x in rs)}


def split_probe(txt):
    res, cur = {}, None
    for ln in txt.split("\n"):
        if ln.startswith("@PROBE "):
            cur = ln.split()[1]
            res[cur] = []
            continue
        if ln.startswith("@WALK "):
            cur = None
        if cur is not None:
            res[cur].append(ln)
    return {k: "\n".join(v) for k, v in res.items()}


def fix_leaf(fn, w, lf, ctx):
    """Adjust `w`'s start state for a stuck leaf. True if it changed something; else records why it is stuck."""
    i = int(lf["stop"].split()[1])
    d = fn.dirs[i]
    k = d.kind()
    if k == "ud2":
        return False
    if k in ("div", "rep"):
        w.unexplained.append("stuck at %d (`%s`), a cut was expected" % (i, d.asm))
        return False
    if not lf["acc"]:
        why = {"ijmp": "an indirect jump (a jump table: `withKnownTable` and a bound)",
               "icall": "an indirect call"}.get(k, "an instruction the executor does not run")
        w.unexplained.append("stuck at %d (`%s`): %s" % (i, d.asm, why))
        return False
    a = lf["acc"][0]
    if a["noaddr"]:
        w.unexplained.append("stuck at %d (`%s`): the address uses an unknown register" % (i, d.asm))
        return False
    n, c, term = a["n"], a["c"], a["term"]
    nl = len(w.lab)
    if a["ok"]:
        if aligned_move(d) and a["bp"] is not None and a["bp"][0] == 0 and w.mode == "E" and not w.stack_align:
            w.stack_align = True
            ctx["stack_align"] = True
            return True
        if k in ("ijmp", "icall"):
            w.unexplained.append("stuck at %d (`%s`): the target loaded is not a label (a jump table needs "
                                 "`withKnownTable` and a bound)" % (i, d.asm))
            return False
        w.unexplained.append("stuck at %d (`%s`): the access is placed, the instruction is not run" % (i, d.asm))
        return False
    if a["bp"] is not None:
        r, o0 = a["bp"]
        off = o0 + c
        if r == 0:
            key = "F" if w.mode == "A" else "P"
            if off < 0:
                ctx["need" + key] = max(ctx.get("need" + key, 0), (-off + 7) // 8 * 8)
                return "global"
            if off + n > ctx[key]:
                w.unexplained.append("stuck at %d (`%s`): a stack access above the return address" % (i, d.asm))
                return False
            w.unexplained.append("stuck at %d (`%s`): a stack access not placed" % (i, d.asm))
            return False
        if 1 <= r <= nl:
            lb = w.lab[r - 1]
            if off >= 0 and off + n > lb["hi"]:
                lb["hi"] = off + n
                return True
        w.unexplained.append("stuck at %d (`%s`): access at offset %d of region %d not placed" % (i, d.asm, off, r))
        return False
    # no region for the term
    m = re.match(r'^X86\.Sym\.label "([^"]*)"$', term)
    if m:
        w.lab.append({"label": m.group(1), "hi": max(c, 0) + n})
        return True
    for al in w.aliases:
        if al["term"] == term:
            w.unexplained.append("stuck at %d (`%s`): an aliased term not placed" % (i, d.asm))
            return False
    if "X86.Sym.ptr 0 " in term and term.startswith("X86.Sym.bin"):
        w.notes.append("alias of a term over a stack pointer at %d: %s" % (i, short(term)))
    w.aliases.append({"term": term, "lo": min(c, 0), "hi": max(c + n, n)})
    return True


def initial_walks(fn, starts, at, aligned):
    walks = []
    for s in starts:
        rsp, rbp = at[s]
        mode = "A" if (rsp is not None and rsp[0] == "A") else "E"
        if aligned and rsp is not None and rsp[0] == "A" and rbp is not None:
            d = fn.dirs[s]
            nxt = frame_step(d, at[s])[0][0]
            if d.ops[-1:] == ["%rsp"] and nxt is not None and nxt[0] == "E":
                mode = "X"
        walks.append(Walk("w%d" % s, s, "E" if mode == "X" else mode))
        walks[-1].exit = mode == "X"
    return walks


def stack_base(w, ctx):
    return ctx["minA"] - ctx["marginF"] if w.mode == "A" else ctx["minE"] - ctx["marginP"]


def propagate(fn, walks, ctx):
    """Registers that hold the same stack address in every leaf reaching a walk's start (a pointer into the frame
    kept across a cut or, callee-saved, across a call): the start state gets them. Optimistic: a register a leaf passes
    on unchanged (`.reg p`) carries what its walk's start is assumed to hold; a clash or any other value rules the
    register out at that start for good. True if a start state changed."""
    ptr = re.compile(r"^X86\.Sym\.ptr 0 (-?\d+)$")
    regq = re.compile(r"^X86\.Sym\.reg \(Reg64\.(\w+)\)$")
    byname = {w.start: w for w in walks}
    bot = ctx.setdefault("bot", set())
    inc = {}
    for w in walks:
        for lf in (w.leaves or []):
            stop = lf["stop"].split()
            if stop[0] == "at":
                s, regs = int(stop[1]), GPRS
            elif stop[0] == "call":
                s, regs = int(stop[1]), CALLEE
            else:
                continue
            if s in byname:
                inc.setdefault(s, []).append((w, w.states.get(lf["state"]), regs))
    val = {(t.start, q): v for t in walks for q, v in t.prop.items()}
    for _ in range(50):
        new = {}
        for s, lst in inc.items():
            t = byname[s]
            for q in GPRS:
                if q == "rsp" or (s, q) in bot:
                    continue
                vs, dead = set(), False
                for w, st, regs in lst:
                    if st is None or q not in regs or w.mode != t.mode:
                        dead = True
                        break
                    term = st["regs"][q] if q in st["regs"] else "X86.Sym.reg (Reg64.%s)" % q
                    m, r = ptr.match(term or ""), regq.match(term or "")
                    if m:
                        vs.add(int(m.group(1)) + stack_base(w, ctx))
                    elif r and (w.start, r.group(1)) not in bot:
                        if (w.start, r.group(1)) in val:
                            vs.add(val[(w.start, r.group(1))])
                    else:
                        dead = True
                        break
                if dead or len(vs) > 1:
                    bot.add((s, q))
                elif vs:
                    new[(s, q)] = vs.pop()
        if new == val:
            break
        val = new
    changed = False
    for t in walks:
        np = {q: v for (s, q), v in val.items() if s == t.start and (s, q) not in bot}
        if np != t.prop:
            t.prop = np
            t.aliases, t.lab = [], []
            changed = True
    return changed


def set_known(fn, walks, at, ctx):
    for w in walks:
        rsp, rbp = at[w.start]
        w.known = [(q, (0, rel - stack_base(w, ctx))) for q, rel in sorted(w.prop.items())
                   if not (q == "rbp" and rbp is not None)]
        if w.mode == "A":
            if rsp is not None and rsp[1] is not None:
                w.known.append(("rsp", (0, rsp[1] - ctx["minA"] + ctx["marginF"])))
        else:
            base = ctx["minE"] - ctx["marginP"]
            if rsp is not None and rsp[0] == "E" and rsp[1] is not None and not w.exit:
                w.known.append(("rsp", (0, rsp[1] - base)))
            if rbp is not None and rbp[0] == "E" and rbp[1] is not None:
                w.known.append(("rbp", (0, rbp[1] - base)))


def sizes(fn, at, ctx):
    minE, minA = 0, 0
    for i in fn.reach:
        rsp = at[i][0]
        if rsp is None or rsp[1] is None:
            continue
        lo = rsp[1] - (8 if fn.dirs[i].kind() in ("call", "icall") else 0)
        if fn.dirs[i].mn == "pushq":
            lo = rsp[1] - 8
        if rsp[0] == "E":
            minE = min(minE, lo)
        else:
            minA = min(minA, lo)
    ctx["minE"], ctx["minA"] = minE, minA
    ctx["P"] = 8 - minE + ctx["marginP"]
    ctx["F"] = -minA + ctx["marginF"]
    if ctx["aligned"] and ctx["F"] % (2 ** ctx["align"]):
        ctx["marginF"] += 2 ** ctx["align"] - ctx["F"] % (2 ** ctx["align"])
        ctx["F"] = -minA + ctx["marginF"]
    if ctx.get("stack_align") and ctx["P"] % 16:
        ctx["marginP"] += 16 - ctx["P"] % 16
        ctx["P"] = 8 - minE + ctx["marginP"]


def fixed_point(args, fn, walks, cuts, at, ctx, scratch):
    for it in range(args.iters):
        sizes(fn, at, ctx)
        set_known(fn, walks, at, ctx)
        for w in walks:
            w.unexplained, w.notes = [], [x for x in w.notes if x.startswith("alias")]
        out = run_walks(args, fn, walks, cuts, ctx)
        rep = parse_report(out)
        probes = split_probe(out)
        if not rep:
            return "lean failed:\n" + out[:4000]
        changed = False
        glob = False
        for w in walks:
            r = rep.get(w.name)
            if r is None:
                w.unexplained = ["no output (Lean error?)"]
                continue
            w.leaves, w.states, w.text = r["leaves"], r["states"], probes.get(w.name, "")
            w.aliases = r.get("aliases", [])
            if r["fail"]:
                w.unexplained.append(r["fail"] if isinstance(r["fail"], str) else
                                     "the walk failed (none): fuel or a branch target that is not its label")
                continue
            if not w.leaves:
                errs = [ln for ln in _cache.get(w.name, ("", ""))[1].split("\n") if "error" in ln]
                w.unexplained.append("no leaves: " + " | ".join(errs[:5]))
                continue
            for lf in w.leaves:
                if lf["stop"].startswith("stuck"):
                    res = fix_leaf(fn, w, lf, ctx)
                    if res == "global":
                        glob = True
                    elif res:
                        changed = True
        for key in ("P", "F"):
            ctx["margin" + key] += ctx.pop("need" + key, 0)
        if not changed and not glob and not args.no_propagate:
            changed = propagate(fn, walks, ctx)
        if not args.quiet:
            print("round %d: %s" % (it, "stack grown" if glob else ("changed" if changed else "fixed point")),
                  file=sys.stderr)
        if not changed and not glob:
            # dedupe Lean-error text
            errs = [ln for ln in out.split("\n") if ": error" in ln]
            if errs:
                return "lean errors:\n" + "\n".join(errs[:20])
            return None
    return "no fixed point after %d rounds" % args.iters


# ---------------------------------------------------------------- emitting the file

def merge_ranges(ws):
    by = {}
    for r, off, n, _ in ws:
        by.setdefault(r, []).append((off, off + n))
    res = []
    for r in sorted(by):
        iv = sorted(by[r])
        cur = list(iv[0])
        for a, b in iv[1:]:
            if a <= cur[1]:
                cur[1] = max(cur[1], b)
            else:
                res.append((r, cur[0], cur[1]))
                cur = [a, b]
        res.append((r, cur[0], cur[1]))
    return res


def overlaps(a, b):
    return a[0] == b[0] and a[1] < b[1] + b[2] and b[1] < a[1] + a[2]


def state_facts(wname, j, st, max_term):
    S = "%s.S%d" % (wname, j)
    facts, omitted = [], 0
    kept = st["keep"]
    if all(q in kept for q in CALLEE):
        facts.append("csOk %s" % S)
        others = [q for q in kept if q not in CALLEE]
    else:
        others = kept
    if others:
        facts.append("keeps %s [%s]" % (S, ", ".join("." + q for q in others)))
    for q in GPRS:
        if q in st["regs"]:
            t = st["regs"][q]
            if t is None:
                facts.append("%s.reg .%s == none" % (S, q))
            elif len(t) <= max_term:
                facts.append("%s.reg .%s == some (%s)" % (S, q, short(t)))
            else:
                omitted += 1
    ws = st["writes"]
    for k, (r, off, n, v) in enumerate(ws):
        if any(overlaps((r, off, n), (r2, o2, n2)) for (r2, o2, n2, _) in ws[:k]):
            continue
        if len(v) <= max_term:
            facts.append("loadSym %s.mem %d %d %d == %s" % (S, r, off, n, short(v)))
        else:
            omitted += 1
    if ws:
        facts.append("writesWithin %s [%s]" % (S, ", ".join("(%d, %d, %d)" % x for x in merge_ranges(ws))))
    else:
        facts.append("%s.mem == []" % S)
    facts.append("%s.regions == %s" % (S, st["regions"]))
    return facts, omitted


def emit(args, fn, walks, cuts, ctx, path, with_checks):
    mod = "Gen%sWalks" % fn.name if not args.prefix else args.prefix
    L = []
    L.append("module\n")
    L.append("public import X86.Spec.Kit")
    L.append("public import X86.Code.F.%s" % fn.name)
    L.append("public meta import X86.Code.F.%s" % fn.name)
    L.append("public meta import X86.Sym\n")
    doc = ("# The walks of `%s`, generated\n\nWritten by `scripts/walkgen.py %s`: a draft for a pilot's walks module. "
           "Walk `wI` starts at directive `I`; the cuts are the loop heads, the divisions, the frame's restores and "
           "joins. Region 0 is the stack: " % (fn.name, fn.name))
    if ctx["aligned"]:
        doc += ("the pushes and the return address (%d bytes) in the entry and exit walks, the frame aligned to "
                "%d bytes (%d bytes below its base) in the others." % (ctx["P"], 2 ** ctx["align"], ctx["F"]))
    else:
        doc += "%d bytes up to the return address's end, RSP at its offset in each walk." % ctx["P"]
    doc += " Further regions are the aliases each walk's accesses need."
    L.append("/-!\n" + wrap_prose(doc) + "\n-/\n")
    L.append("namespace X86.Pilot.%s\n" % mod)
    L.append("open X86.Sym X86.Code.F.%s\n" % fn.name)
    L.append("@[expose] public section\n")
    L.append("/-- The registers a state leaves as they were. -/")
    L.append("def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)\n")
    cl = ", ".join(map(str, cuts))
    for w in walks:
        dd = fn.dirs[w.start]
        what = "the entry" if w.start == 0 else ("`%s`" % (dd.label + ":" if dd.label else dd.asm))
        doc = "Walk `%s` from directive %d, %s" % (w.name, w.start, what)
        if w.lab:
            doc += "; " + ", ".join("region %d at `%s`" % (k + 1, l["label"]) for k, l in enumerate(w.lab))
        if w.aliases:
            nb = 1 + len(w.lab)
            doc += "; regions " + ", ".join("%d at `%s`%s" % (nb + k, short(a["term"]), "" if a["lo"] >= 0 else
                                                               " %d" % a["lo"]) for k, a in enumerate(w.aliases))
        doc = doc.replace("`", "`")
        L.append("/-- " + wrap_prose(doc + ".", 4, 110) + " -/")
        L.append(wrap("def S%d : SState := %s" % (w.start, state_expr(fn, w, ctx)), 4))
    L.append("")
    for w in walks:
        L.append(wrap("sym_walk %s := run code jumps [%s] %d S%d" % (w.name, cl, w.start, w.start), 4))
    L.append("")
    if with_checks:
        for w in walks:
            if not w.states:
                continue
            facts = []
            for j in sorted(w.states):
                fs, om = state_facts(w.name, j, w.states[j], args.max_term)
                facts.extend(fs)
            body = "theorem %s_ok : (%s) = true := by\n  decide +kernel" % (w.name, " && ".join(facts))
            L.append(wrap_conj(body))
            L.append("")
    L.append("end\n")
    L.append("end X86.Pilot.%s" % mod)
    with open(path, "w") as f:
        f.write("\n".join(L) + "\n")
    return "X86.Pilot." + mod


def wrap_prose(s, indent=0, width=118):
    if "\n\n" in s:
        return "\n\n".join(wrap_prose(x, indent, width) for x in s.split("\n\n"))
    words, lines, cur = s.split(" "), [], ""
    for wd in words:
        if cur and len(cur) + 1 + len(wd) > width:
            lines.append(cur)
            cur = wd
        else:
            cur = (cur + " " + wd) if cur else wd
    lines.append(cur)
    return "\n".join(lines)


def wrap_conj(body, width=118):
    head, _, rest = body.partition(" : (")
    conj, _, tail = rest.rpartition(") = true := by")
    facts = conj.split(" && ")
    lines, cur = [], head + " : ("
    for k, f in enumerate(facts):
        piece = f + (" &&" if k < len(facts) - 1 else ") = true := by")
        if len(cur) + 1 + len(piece) > width and cur.strip():
            lines.append(cur.rstrip())
            cur = "    "
        if len(cur) + len(piece) > width:
            sub = wrap(cur + piece, 6, width).split("\n")
            lines.extend(sub[:-1])
            cur = sub[-1] + " "
        else:
            cur += piece + " "
    lines.append(cur.rstrip())
    return "\n".join(lines) + tail


# ---------------------------------------------------------------- comparison with hand-written walks

def compare(args, fn, walks, cuts, ctx, handfile):
    with open(handfile) as f:
        hsrc = f.read()
    mod = os.path.relpath(handfile, args.root)[:-5].replace("/", ".")
    ns = re.search(r"^namespace (\S+)", hsrc, re.M).group(1)
    hw = re.findall(r"^sym_walk (\w+) := run code jumps \[([\d, ]*)\] (\d+) (.+)$", hsrc, re.M)
    src = scratch_header(fn.name, mod) + "def wgMem : List (Nat × AddrExpr × Nat × Bool) := []\n"
    src += "open %s in\n" % ns if False else ""
    gen = {w.start: w for w in walks}
    for name, hc, i, st in hw:
        st = st.strip()
        st = "(%s.%s)" % (ns, st[1:-1]) if st.startswith("(") else "%s.%s" % (ns, st)
        src += '#eval IO.println ("@WALK %s\\n" ++ WG.report wgMem (run code jumps [%s] %s %s))\n' % (name, hc, i, st)
        g = gen.get(int(i))
        if g is not None:
            src += "def wgS_%s : SState := %s\n" % (name, state_expr(fn, g, ctx))
            src += '#eval IO.println ("@WALK g_%s\\n" ++ WG.report wgMem (run code jumps [%s] %s wgS_%s))\n' % (
                name, hc, i, name)
    path = os.path.join(args.root, ".walkgen", "Cmp_%s.lean" % fn.name)
    with open(path, "w") as f:
        f.write(src)
    out, err = run_lean(args, path, timeout=args.timeout)
    if err:
        return "compare: " + err
    rep = parse_report(out)
    lines = ["== hand-written walks (%s) against the generated ones" % os.path.basename(handfile)]
    for name, hc, i, st in hw:
        r = rep.get(name)
        if r is None:
            lines.append("%s: no output; %s" % (name, "; ".join(l for l in out.split("\n") if "error" in l)[:300]))
            continue
        hs = sorted(set(stop_key(lf["stop"]) for lf in r["leaves"]))
        g = gen.get(int(i))
        gs = sorted(set(stop_key(lf["stop"]) for lf in (g.leaves or []))) if g else None
        rg = rep.get("g_" + name)
        gh = sorted(set(stop_key(lf["stop"]) for lf in rg["leaves"])) if rg else None
        same = ("same leaves" if gh == hs else "DIFFERENT leaves") + " from the generated state with these cuts"
        lines.append("%s from %s cuts [%s]: %s\n    hand:            %s\n    gen, hand cuts:  %s\n"
                     "    gen, own cuts:   %s" % (name, i, hc, same if g else "no generated walk there", hs, gh, gs))
    return "\n".join(lines)


def stop_key(s):
    if s.startswith("ret"):
        return "ret"
    if s.startswith("call"):
        return " ".join(s.split()[:2])
    return s


# ---------------------------------------------------------------- main

def main():
    ap = argparse.ArgumentParser(description="Draft a function's walks module.")
    ap.add_argument("name")
    ap.add_argument("--root", default=os.getcwd())
    ap.add_argument("--out")
    ap.add_argument("--prefix")
    ap.add_argument("--cuts", default="")
    ap.add_argument("--path-limit", type=int, default=48)
    ap.add_argument("--iters", type=int, default=25)
    ap.add_argument("--timeout", type=int, default=900)
    ap.add_argument("--no-checks", action="store_true")
    ap.add_argument("--max-term", type=int, default=400)
    ap.add_argument("--build")
    ap.add_argument("--compare")
    ap.add_argument("--keep", action="store_true")
    ap.add_argument("--no-unroll", action="store_true")
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--explore", type=int, default=400)
    ap.add_argument("--no-propagate", action="store_true")
    ap.add_argument("--unroll-fuel", type=int, default=6000)
    ap.add_argument("--lean", default="lake env lean")
    ap.add_argument("--quiet", action="store_true")
    ap.add_argument("--verbose", action="store_true")
    ap.add_argument("--no-split-calls", action="store_true")
    ap.add_argument("--split-rounds", type=int, default=6)
    args = ap.parse_args()
    os.environ["PATH"] = os.path.expanduser("~/.elan/bin") + ":" + os.environ.get("PATH", "")
    code = os.path.join(args.root, "X86", "Code", "F", args.name + ".lean")
    dirs, jumps = parse_code(code)
    fn = Func(args.name, dirs, jumps)
    extra = [int(x) for x in args.cuts.split(",") if x.strip()]
    heads, at, aligned, starts, cuts, restores = plan(fn, extra, args.path_limit)
    ctx = {"marginP": 0, "marginF": 0, "aligned": aligned, "align": 5}
    if aligned:
        for i in fn.reach:
            d = fn.dirs[i]
            if d.mn == "andq" and d.ops[-1:] == ["%rsp"]:
                k = -imm(d.ops[0])
                ctx["align"] = k.bit_length() - 1
        ctx["marginF"] = 0
    walks = initial_walks(fn, starts, at, aligned)
    align_all = not aligned and any(aligned_move(fn.dirs[i]) and fn.dirs[i].addrs for i in fn.reach)
    if align_all:
        # an aligned vector move may reach the stack through a pointer kept in a register: the ABI's 16-byte RSP
        ctx["stack_align"] = True
        for w in walks:
            w.stack_align = w.mode == "E" and not w.exit
    os.makedirs(os.path.join(args.root, ".walkgen"), exist_ok=True)
    scratch = os.path.join(args.root, ".walkgen", "Probe_%s.lean" % fn.name)
    if not args.quiet:
        print("%s: %d directives, loop heads %s, starts %s, cuts %s%s" % (
            fn.name, fn.n, sorted(heads), starts, cuts, ", aligned frame" if aligned else ""), file=sys.stderr)
    err = fixed_point(args, fn, walks, cuts, at, ctx, scratch)
    for _ in range(0 if args.no_unroll else 3):
        cand = [h for h in sorted(set(heads) - set(extra)) if h in cuts and simple_loop(fn, h, cuts)]
        un = unroll_test(args, fn, walks, cuts, cand, ctx, scratch) if cand else set()
        if not un:
            break
        if un:
            if not args.quiet:
                print("loops unrolled (constant trip count): %s" % sorted(un), file=sys.stderr)
            cuts = [c for c in cuts if c not in un]
            keep = set(cuts) | {0} | {i + 1 for i in fn.reach if fn.dirs[i].kind() in ("call", "icall", "div", "rep")}
            walks = [w for w in walks if w.start in keep]
            err = fixed_point(args, fn, walks, cuts, at, ctx, scratch)
    multi0, added = several_rets(walks), []
    for _ in range(0 if args.no_split_calls else args.split_rounds):
        new = split_calls(fn, walks, cuts, at)
        if not new:
            break
        if not args.quiet:
            print("walks reaching calls with different return addresses: %s; cuts added %s" % (
                [n for n, _ in several_rets(walks)], new), file=sys.stderr)
        old = {w.start: walk_graph(fn, w.start, set(cuts)) for w in walks}
        added += new
        cuts = sorted(set(cuts) | set(new))
        for w in walks:
            if walk_graph(fn, w.start, set(cuts)) != old[w.start]:
                w.aliases, w.lab = [], []
        have = {w.start for w in walks}
        fresh = initial_walks(fn, [s for s in new if s not in have], at, aligned)
        for w in fresh:
            w.stack_align = align_all and w.mode == "E" and not w.exit
        walks = sorted(walks + fresh, key=lambda w: w.start)
        err = fixed_point(args, fn, walks, cuts, at, ctx, scratch)
    multi = several_rets(walks)
    overl = [(w.name, o) for w in walks for o in overlaps_of(w)]
    out = args.out or os.path.join(args.root, "X86", "Pilot", "Gen%sWalks.lean" % fn.name)
    mod = emit(args, fn, walks, cuts, ctx, out, not args.no_checks)
    summary = []
    summary.append("%s: walks %s, cuts %s" % (fn.name, [w.name for w in walks], cuts))
    if err:
        summary.append("FIXED POINT: " + err)
    for p in fn.problems:
        summary.append("frame: " + p)
    if added:
        summary.append("SPLIT CALLS: cuts %s added; walks reaching calls with different return addresses: %d before "
                       "(%s), %d after" % (added, len(multi0), ", ".join(n for n, _ in multi0), len(multi)))
    for n, rs in multi:
        summary.append("SEVERAL RETURN ADDRESSES: %s reaches calls returning to %s (a walk environment has one: cut "
                       "between them, `--cuts`)" % (n, ", ".join(map(str, rs))))
    for n, o in overl:
        summary.append("OVERLAPPING REGIONS (Env.WF.disjoint): %s: %s" % (n, o))
    for w in walks:
        summary.append("\n== %s from %d (%d leaves)" % (w.name, w.start, len(w.leaves or [])))
        for lf in (w.leaves or []):
            summary.append("  leaf %d: %s, S%d" % (lf["k"], lf["stop"].split(" @@ ")[0], lf["state"]))
        for u in w.unexplained:
            summary.append("  UNEXPLAINED " + u)
        for u in w.notes:
            summary.append("  NOTE " + u)
        summary.append(w.text)
    if args.compare:
        summary.append(compare(args, fn, walks, cuts, ctx, args.compare))
    built = None
    if args.build:
        cmd = args.build.replace("{mod}", mod)
        p = subprocess.run(cmd, shell=True, capture_output=True, text=True, cwd=args.root)
        built = p.returncode == 0
        summary.append("\n== build `%s`: exit %d\n%s" % (cmd, p.returncode, (p.stdout + p.stderr)[-6000:]))
    sfile = os.path.join(args.root, ".walkgen", fn.name + ".txt")
    with open(sfile, "w") as f:
        f.write("\n".join(summary) + "\n")
    unexp = sum(len(w.unexplained) for w in walks)
    extra_info = ""
    if multi:
        extra_info += ", %d walks with several return addresses" % len(multi)
    if overl:
        extra_info += ", %d walks with overlapping regions" % len({n for n, _ in overl})
    print("%s: wrote %s (%d walks, %d leaves, %d unexplained%s)%s; summary %s" % (
        fn.name, out, len(walks), sum(len(w.leaves or []) for w in walks), unexp, extra_info,
        "" if built is None else (", built" if built else ", BUILD FAILED"), sfile))
    if added:
        print("  split calls: %d cuts added %s; walks with several return addresses %d before, %d after" % (
            len(added), added, len(multi0), len(multi)))
    if err:
        print("  " + err.split("\n")[0])
    if not args.keep:
        try:
            os.remove(scratch)
        except OSError:
            pass
    return 0 if (not err and unexp == 0 and not multi and built is not False) else 1


if __name__ == "__main__":
    sys.exit(main())

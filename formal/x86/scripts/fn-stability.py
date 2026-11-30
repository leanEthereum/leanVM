#!/usr/bin/env python3
"""Which functions an edit changes in the x86 binary the proofs are about: a per-function differ over two of rustc's
assembly outputs of `fv_entry` (`target/fv/fv_entry.s`, as `build.sh` writes it), no Lean needed.

Usage:
  fn-stability.py OLD.s NEW.s [--edited PATH ...] [--all] [--json OUT]   compare two builds
  fn-stability.py BUILD.s --hashes OUT.tsv                               write each reachable function's hash

Each function reachable from the entry (`leanvm_fv_prove`; through calls, jumps, taken addresses and the data the code
reads, vtables included, as `reach.py` does) is hashed over its
normalized body:
- debug and unwind directives (`.loc`, `.file`, `.cfi_*`) and labels nothing jumps to are dropped;
- the function's own labels are renamed in order (`L0`, `L1`, ...);
- a function symbol is its demangled name without crate disambiguators or legacy hashes (`F[name]`), so a callee's
  rename, a crate hash or a toolchain flag that moves symbols changes nothing;
- a data label (constant pool, string, jump table, switch table, vtable, static) is its contents' hash (`D[...]`),
  recursively through the symbols the data names, so constant-pool renumbering does not count but a changed constant
  does.

The differ also counts, per changed function, the lines that differ (`diff`) and the instructions in basic blocks the
old body does not have, jump targets erased (`new blocks`): what a walk-level re-proof would redo.

Matched by name, a function is `same` (equal hash), `renamed` (an unmatched one's body under a new name), `regalloc` (equal after also erasing registers, immediates and
displacements: the same instructions over other registers or stack slots, still a new proof), `changed`, `added` or
`removed`. With `--edited`, a changed function whose debug lines name an edited file holds the edited code (`own`);
any other changed function is a ripple (`ripple`: a callee's signature, attributes or inlining decision changed it).
"""

import argparse
import collections
import difflib
import hashlib
import json
import re
import subprocess
import sys

ENTRY = "leanvm_fv_prove"
ASSUMED = []
DROP = (".loc", ".file", ".cfi_", ".type", ".size", ".globl", ".hidden", ".weak", ".section", ".text", ".Ltmp")
DATA_DIRECTIVES = (".quad", ".long", ".short", ".byte", ".word", ".int", ".4byte", ".8byte", ".2byte", ".value")
TOKEN = re.compile(r"(?<![%\w.])([A-Za-z_.][\w.$]*)")
LABEL = re.compile(r"^([^\s#:\"]+):")


def demangle(names):
    """Mangled -> demangled without crate disambiguators (`[0123abcd]`) and legacy hashes (`::h0123...`)."""
    names = sorted(names)
    try:
        out = subprocess.run(["c++filt"], input="\n".join(names), capture_output=True, text=True, check=True).stdout
        pretty = out.splitlines()
    except (OSError, subprocess.CalledProcessError):
        pretty = names
    if len(pretty) != len(names):
        pretty = names
    clean = lambda p: re.sub(r"::h[0-9a-f]{16}$", "", re.sub(r"\[[0-9a-f]{1,16}\]", "", p))
    return {n: clean(p) for n, p in zip(names, pretty)}


class Asm:
    """One assembly file: its functions' bodies, its data items, its source files."""

    def __init__(self, path):
        self.path = path
        self.files = {}  # .file number -> path
        self.funcs = collections.OrderedDict()  # mangled name -> list of body lines (raw, comments stripped)
        self.data = {}  # data label -> list of content lines
        self.locs = collections.defaultdict(set)  # function -> .file numbers its .loc lines name
        func_names = set()
        lines = open(path, encoding="utf-8", errors="replace").read().split("\n")
        for l in lines:
            m = re.match(r"\s*\.type\s+([^,]+),\s*@function", l)
            if m:
                func_names.add(m.group(1))
        section, current, pending = ".text", None, []
        for raw in lines:
            line = raw if '"' in raw else raw.split("#", 1)[0]
            s = line.strip()
            if not s:
                continue
            m = re.match(r"\.file\s+(\d+)\s+\"([^\"]*)\"(?:\s+\"([^\"]*)\")?", s)
            if m:
                self.files[int(m.group(1))] = m.group(3) or m.group(2)
                continue
            if current is not None:
                if re.match(r"^\.Lfunc_end\d+:", s):
                    current = None
                    continue
                m = re.match(r"\.loc\s+(\d+)", s)
                if m:
                    self.locs[current].add(int(m.group(1)))
                    continue
                self.funcs[current].append(s)
                continue
            if s.startswith(".section") or s in (".text", ".data", ".bss") or s.startswith((".pushsection", ".popsection")):
                section = s.split()[1].split(",")[0] if s.startswith(".section") else s
                pending = []
                continue
            m = LABEL.match(s)
            if m:
                name = m.group(1)
                if name in func_names:
                    current, pending = name, []
                    self.funcs[name] = []
                    continue
                if section.startswith(".debug") or name.startswith((".Lfunc_", ".Ltmp", ".Lsec_end", ".Ldebug")):
                    pending = []
                    continue
                pending.append(name)
                self.data[name] = []
                rest = s[len(name) + 1 :].strip()
                if rest:
                    self.data[name].append(rest)
                continue
            if pending and not section.startswith(".debug"):
                if s.startswith((".p2align", ".size", ".type", ".globl", ".hidden", ".weak")):
                    continue
                for p in pending:
                    self.data[p].append(s)
        syms = set(self.funcs)
        for body in list(self.funcs.values()) + list(self.data.values()):
            for l in body:
                syms.update(t for t in TOKEN.findall(l) if t.startswith(("_R", "_Z")))
        self.pretty = demangle(syms)

    def name(self, sym):
        return self.pretty.get(sym, sym)

    def data_hash(self, label, labels, stack=()):
        """Contents' hash of a data item, its function-local labels (a jump table's targets) renamed by `labels`."""
        if label in stack:
            return "cycle"
        out = []
        for l in self.data[label]:
            if l.startswith(DATA_DIRECTIVES):
                l = TOKEN.sub(lambda m: self.token(m.group(1), labels, stack + (label,)), l)
            out.append(l)
        h = hashlib.sha256("\n".join(out).encode()).hexdigest()[:12]
        return h if label.startswith(".L") else f"{self.name(label)}|{h}"

    def token(self, t, labels, stack=()):
        if t in labels:
            return labels[t]
        if t in self.funcs:
            return f"F[{self.name(t)}]"
        if t in self.data:
            return f"D[{self.data_hash(t, labels, stack)}]"
        if t.startswith(("_R", "_Z")):
            return f"F[{self.name(t)}]"
        return t

    def normalize(self, f):
        """The function's body normalized: (lines, instruction count, the symbols it references)."""
        body = [l for l in self.funcs[f] if not l.startswith(DROP)]
        defined = [LABEL.match(l).group(1) for l in body if LABEL.match(l)]
        used = set()
        for l in body:
            if not LABEL.match(l):
                used.update(TOKEN.findall(l))
        defined_set = set(defined)
        for t in list(used):  # targets a jump table names
            if t in self.data and t.startswith(".LJTI"):
                for l in self.data[t]:
                    used.update(x for x in TOKEN.findall(l) if x in defined_set)
        labels = {d: f"L{i}" for i, d in enumerate(d for d in defined if d in used)}
        out, insns, refs = [], 0, set()
        for l in body:
            m = LABEL.match(l)
            if m:
                if m.group(1) in labels:
                    out.append(labels[m.group(1)] + ":")
                continue
            if not l.startswith("."):
                insns += 1
            refs.update(t for t in TOKEN.findall(l) if t in self.funcs or t in self.data or t.startswith(("_R", "_Z")))
            out.append(TOKEN.sub(lambda m: self.token(m.group(1), labels), l))
        return out, insns, refs

    def data_symbols(self, label, seen):
        """Functions and data a data item names, transitively."""
        if label in seen:
            return
        seen.add(label)
        for l in self.data[label]:
            if l.startswith(DATA_DIRECTIVES):
                for t in TOKEN.findall(l):
                    if t in self.data:
                        self.data_symbols(t, seen)
                    elif t in self.funcs:
                        seen.add(t)

    def reachable(self, entry=ENTRY, assumed=ASSUMED):
        """Function -> (normalized lines, instructions), over the functions reachable from `entry`."""
        norm, todo, seen = {}, [entry], {entry}
        while todo:
            f = todo.pop()
            lines, insns, refs = self.normalize(f)
            norm[f] = (lines, insns)
            if any(self.name(f) == a or self.name(f).startswith(a + "::<") for a in assumed):
                norm[f] = (lines, insns, "assumed")
                continue
            nexts = set()
            for t in refs:
                if t in self.funcs:
                    nexts.add(t)
                elif t in self.data:
                    found = set()
                    self.data_symbols(t, found)
                    nexts.update(x for x in found if x in self.funcs)
            for g in sorted(nexts - seen):
                seen.add(g)
                todo.append(g)
        return norm

    def source_files(self, f):
        return {self.files.get(n, "?") for n in self.locs[f]}


SHAPE = [(re.compile(r"%[a-z0-9]+"), "%r"), (re.compile(r"\$-?(?:0x)?[0-9a-f]+"), "$i"), (re.compile(r"-?\b\d+\("), "n(")]


def shape(lines):
    out = []
    for l in lines:
        for pat, rep in SHAPE:
            l = pat.sub(rep, l)
        out.append(l)
    return out


def digest(lines):
    return hashlib.sha256("\n".join(lines).encode()).hexdigest()


def blocks(lines):
    """Basic blocks (split at labels and after jumps), jump targets erased: what a walk-level re-proof could reuse."""
    out, cur = [], []
    for l in lines:
        if re.match(r"^L\d+:$", l):
            if cur:
                out.append(tuple(cur))
            cur = []
            continue
        cur.append(re.sub(r"\bL\d+\b", "L", l))
        if l.startswith(("j", "ret", "ud2")):
            out.append(tuple(cur))
            cur = []
    if cur:
        out.append(tuple(cur))
    return out


def new_block_insns(old, new):
    """Instructions of `new` in blocks that `old` does not have (as a multiset)."""
    pool = collections.Counter(blocks(old))
    n = 0
    for b in blocks(new):
        if pool[b]:
            pool[b] -= 1
        else:
            n += sum(1 for l in b if not l.startswith("."))
    return n


def table(asm):
    """Reachable functions by name: name -> list of (mangled, lines, insns, assumed)."""
    by = collections.defaultdict(list)
    for f, v in asm.reachable().items():
        by[asm.name(f)].append((f, v[0], v[1], len(v) > 2))
    return by


def hashes(path, out):
    asm = Asm(path)
    by = table(asm)
    with open(out, "w") as w:
        w.write("# name\tsha256 of the normalized body\tinstructions\tshape sha256\n")
        for name in sorted(by):
            for i, (f, lines, insns, _) in enumerate(by[name]):
                w.write(f"{name}{'#%d' % i if i else ''}\t{digest(lines)}\t{insns}\t{digest(shape(lines))}\n")
    print(f"{sum(len(v) for v in by.values())} functions written to {out}")


def crate(name):
    m = re.search(r"([a-z_][a-z0-9_]*)::", name)
    return m.group(1) if m else "?"


def compare(old_path, new_path, edited, show_all, json_out):
    old, new = Asm(old_path), Asm(new_path)
    a, b = table(old), table(new)
    def row(name, kind, x, y):
        delta, fresh = 0, 0
        if kind not in ("same", "renamed"):
            sm = difflib.SequenceMatcher(None, x[1], y[1], autojunk=False)
            delta = sum(max(i2 - i1, j2 - j1) for op, i1, i2, j1, j2 in sm.get_opcodes() if op != "equal")
            fresh = new_block_insns(x[1], y[1])
        files = new.source_files(y[0])
        own = bool(edited) and any(f.endswith(e) or e.endswith(f) for f in files for e in edited)
        return dict(name=name, kind=kind, old=x[2], new=y[2], delta=delta, fresh=fresh, own=own, assumed=y[3])

    rows, gone, born = [], [], []
    for name in sorted(set(a) | set(b)):
        xs, ys = list(a.get(name, [])), list(b.get(name, []))
        pairs = []
        for x in list(xs):  # identical bodies first, then in file order
            for y in ys:
                if digest(x[1]) == digest(y[1]):
                    pairs.append((x, y))
                    xs.remove(x)
                    ys.remove(y)
                    break
        while xs and ys:
            pairs.append((xs.pop(0), ys.pop(0)))
        for x, y in pairs:
            if digest(x[1]) == digest(y[1]):
                kind = "same"
            elif digest(shape(x[1])) == digest(shape(y[1])):
                kind = "regalloc"
            else:
                kind = "changed"
            rows.append(row(name, kind, x, y))
        gone += [(name, x) for x in xs]
        born += [(name, y) for y in ys]
    # A function whose name changed (a generic argument such as an array length, a closure's number): `renamed` if its
    # body did not, else compared with the old one of the same name up to numbers.
    for gname, x in list(gone):
        for bname, y in born:
            if digest(x[1]) == digest(y[1]) or re.sub(r"\d+", "#", gname) == re.sub(r"\d+", "#", bname):
                kind = "renamed" if digest(x[1]) == digest(y[1]) else "changed"
                rows.append(row(f"{gname} => {bname}", kind, x, y))
                gone.remove((gname, x))
                born.remove((bname, y))
                break
    rows += [dict(name=n, kind="removed", old=x[2], new=0, delta=x[2], fresh=0, own=False, assumed=x[3]) for n, x in gone]
    rows += [dict(name=n, kind="added", old=0, new=y[2], delta=y[2], fresh=y[2], own=False, assumed=y[3]) for n, y in born]

    proved = [r for r in rows if not r["assumed"]]
    count = collections.Counter(r["kind"] for r in proved)
    insn = collections.Counter()
    for r in proved:
        insn[r["kind"]] += r["new"] if r["kind"] != "removed" else r["old"]
    total_old = sum(r["old"] for r in proved)
    total_new = sum(r["new"] for r in proved)
    touched = [r for r in proved if r["kind"] in ("regalloc", "changed", "added")]
    print(f"old {old_path}: {sum(1 for r in proved if r['kind'] != 'added')} functions, {total_old} instructions")
    print(f"new {new_path}: {sum(1 for r in proved if r['kind'] != 'removed')} functions, {total_new} instructions")
    for k in ("same", "renamed", "regalloc", "changed", "added", "removed"):
        print(f"{k:9} {count[k]:5} functions {insn[k]:7} instructions")
    reprove = sum(r["new"] for r in touched)
    print(f"to re-prove: {len(touched)} functions, {reprove} instructions ({100 * reprove / max(total_new, 1):.1f}%),"
          f" lines changed {sum(r['delta'] for r in touched)}, instructions in new blocks {sum(r['fresh'] for r in touched)}")
    if edited:
        own = [r for r in touched if r["own"]]
        print(f"holding the edited code: {len(own)} functions; ripple: {len(touched) - len(own)} functions, "
              f"{sum(r['new'] for r in touched if not r['own'])} instructions")
    print()
    listed = rows if show_all else [r for r in rows if r["kind"] != "same"]
    for r in sorted(listed, key=lambda r: (r["kind"], -r["new"])):
        tag = "own" if r["own"] else ("ripple" if edited else "")
        print(f"{r['kind']:9} {r['old']:6} -> {r['new']:6}  diff {r['delta']:5}  new blocks {r['fresh']:5}  {tag:6} "
              f"{r['name'][:150]}")
    if json_out:
        json.dump(dict(rows=rows, total_old=total_old, total_new=total_new), open(json_out, "w"), indent=1)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("old")
    ap.add_argument("new", nargs="?")
    ap.add_argument("--edited", nargs="*", default=[], help="source paths the edit touched, relative to the repository")
    ap.add_argument("--all", action="store_true", help="list unchanged functions too")
    ap.add_argument("--json", help="write the rows as JSON")
    ap.add_argument("--hashes", help="write each reachable function's hash to this TSV (one build)")
    args = ap.parse_args()
    if args.hashes:
        hashes(args.old, args.hashes)
    elif args.new:
        compare(args.old, args.new, args.edited, args.all, args.json)
    else:
        sys.exit("give two builds, or one and --hashes")


if __name__ == "__main__":
    main()

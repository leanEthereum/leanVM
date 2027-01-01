#!/usr/bin/env python3
"""The values and statements the proofs cite by name, as data: `LeanVM/Guest/Data/ValNames/<f>.lean`.

    python3 -I scripts/val-names/gen.py [--check | --accept] [--dump FILE]
    python3 -I scripts/val-names/gen.py --name F NAME NUMBER [--dump FILE]

Scans the hand-written Lean files for `val% f "name"` (and its short form `v% "name"`), `pos% f "name"` and
`span% f "a" "b"` (`Guest/ValRef.lean`), and
the rule files `scripts/core-mode/fn/*.py` for `val('f', 'name')`, `valf('f', 'name')`, `pos('f', 'name')` (`fnrules`),
and writes, for each cited function `f`, the numerals of the names cited: `V.«f/name»` a value's number, `S.«f/name»` the
position of the top-level statement that names it first (`ret`, a body's final `ret`; `NAME+d` the statement `d` past
`NAME`'s, those between naming no new value).

`scripts/val-names/names.tsv` says which value a name is, by the text around the value's first line in the function
(`guest-core --dump`: a parameter, or a statement; the values' numbers erased, a callee by its stable name): a row
`f name column before after`, with `column` the value's place in its line, `before` the digest of the `WINDOW` lines up to
and with it, `after` of the `WINDOW` lines from it on, each followed by `:i/n` when it is number `i` (from 0) of `n` equal
ones. Either side finds the name, so an edit loses the names of the lines it changes, of the lines between two edits
closer than twice `WINDOW`, and of repeated lines whose count it changes; the others follow their values. A name whose
sides find two places is lost too. A name found at a wrong place fails the proof that cites it, never soundness. Each run
rewrites the rows of the names both sides find and drops those of names nothing cites and of functions the guest no
longer has; the other rows stay, so undoing the edit finds their names again. It prints each name whose number differs
from the last run's.

A family's name is one number in every member the guest has. A member without a row, a new specialization, takes the value
the other members' rows find in it.

A cited name that is not found fails, naming the proofs that cite it, after every file is written with the names that
are. So does a name one side alone finds, to check: `--accept` rewrites its row too, once the proofs pass. `--name F NAME
NUMBER` gives a cited name, new or lost, to value `NUMBER` of `F` (`guest-core --show`), or of every member of a family
`f__L` or `f__L_loop0`, then does the rest. `--check` writes nothing and fails when a file differs. Run from `lean_vm`.
"""
import collections, concurrent.futures, hashlib, os, re, subprocess, sys, tempfile

sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import genfiles  # noqa: E402

OUT = os.path.join("LeanVM", "Guest", "Data", "ValNames")
TSV = os.path.join("scripts", "val-names", "names.tsv")
TSV_HEAD = "# The values the proofs cite by name; scripts/val-names/gen.py describes the rows and rewrites them.\n"
WINDOW = 4
SKIP = (os.path.join("LeanVM", "Guest", "Data"), os.path.join("LeanVM", "Guest", "Pack"))
CITE = re.compile(r'\b(valf|val|pos)%((?:\s+«?[A-Za-z0-9_]+»?)+)\s+"([^"]+)"')
SPAN = re.compile(r'\bspan%\s+«?([A-Za-z0-9_]+)»?\s+"([^"]+)"\s+"([^"]+)"')
PYCITE = re.compile(r"\b(valf|val|pos)\(\s*'([A-Za-z0-9_]+)'\s*,\s*(?:'(_[A-Za-z0-9_]+)'\s*,\s*)?'([^']+)'\s*\)")
FN = re.compile(r'\bset_option\s+guest\.valFn\s+"([^"]*)"|\bv%\s+("[^"]+")')


def spelled(text):
    """`text` with each `v% "name"` spelled `val% f "name"` (`valf%`, a family's), `f` the last `guest.valFn` above."""
    fn = [""]

    def one(m):
        if not m.group(2): fn[0] = m.group(1); return m.group(0)
        fam = re.fullmatch(r'(\w+)__L(_\w+)?', fn[0])
        return f"valf% {' '.join(g for g in fam.groups() if g)} {m.group(2)}" if fam else f"val% {fn[0]} {m.group(2)}"
    return FN.sub(one, text)


def cited():
    out = {}
    for top in ("LeanVM", "tests"):
        for d, _, fs in os.walk(top):
            if d.startswith(SKIP):
                continue
            for f in fs:
                if f.endswith(".lean"):
                    p = os.path.join(d, f)
                    text = re.sub(r'--[^\n]*', '', re.sub(r'/-.*?-/', '', open(p, encoding="utf-8").read(), flags=re.S))
                    text = spelled(text)
                    for m in CITE.finditer(text):
                        kind = {"val": "V", "valf": "F", "pos": "S"}[m.group(1)]
                        ids = re.findall(r'«?([A-Za-z0-9_]+)»?', m.group(2))
                        # `valf% f "n"`, `valf% f «_loop0» "n"`: the family `f__L`, `f__L_loop0`
                        keys = [ids[0] + "__L" + "".join(ids[1:])] if kind == "F" else ids
                        for key in keys:
                            out.setdefault(key, {}).setdefault((kind, m.group(3)), set()).add(p)
                    for m in SPAN.finditer(text):
                        for n in m.group(2, 3):
                            out.setdefault(m.group(1), {}).setdefault(("S", n), set()).add(p)
    # the rule files cite them as `val('f', 'name')`, `valf('f', ['suffix',] 'name')`, `pos('f', 'name')` (`fnrules`)
    rules = os.path.join("scripts", "core-mode", "fn")
    for f in sorted(os.listdir(rules)) if os.path.isdir(rules) else []:
        if f.endswith(".py"):
            p = os.path.join(rules, f)
            text = re.sub(r'#[^\n]*', '', open(p, encoding="utf-8").read())
            for m in PYCITE.finditer(text):
                kind = {"val": "V", "valf": "F", "pos": "S"}[m.group(1)]
                ids = [m.group(2)] + ([m.group(3)] if m.group(3) else [])
                key = ids[0] + "__L" + "".join(ids[1:]) if kind == "F" else ids[0]
                out.setdefault(key, {}).setdefault((kind, m.group(4)), set()).add(p)
    return out


VALUE = re.compile(r'%#0(?:\[(\d+)\])?')
CALLEE = re.compile(r'#(\d+)(?=\(| \|)')


class Body:
    """A core function's text: its lines, the parameters' first, and where each value is first named."""

    def __init__(self, text, callees):
        head, *rest = text
        self.lines, self.places, self.stmt, self.at = [], [], [], {}
        top, self.new = -1, set()
        for line in ["  param " + m.group(0) for m in VALUE.finditer(head)] + rest:
            param = line.startswith("  param ")
            if not param and line[2] != " " and line != "  else:":
                top += 1
            for col, m in enumerate(VALUE.finditer(line)):
                v = int(m.group(1) or 0)
                if v not in self.at:
                    self.at[v] = (len(self.lines), col)
                    if not param: self.new.add(top)
            self.lines.append(CALLEE.sub(lambda m: "#" + callees[int(m.group(1))], VALUE.sub("%", line)))
            self.places.append([int(m.group(1) or 0) for m in VALUE.finditer(line)])
            self.stmt.append(max(top, 0))
        self.ret = top if rest and re.match("  return", rest[-1]) else None
        self.sides = None

    def windows(self):
        """Each line's `before` and `after` digests, and the lines of each digest, by side."""
        if self.sides is None:
            pad = [""] * (WINDOW - 1)
            ls, n = pad + self.lines + pad, len(self.lines)
            def digest(w): return hashlib.blake2b("\n".join(w).encode(), digest_size=6).hexdigest()
            self.sides = []
            for d in (0, WINDOW - 1):
                keys, where = [digest(ls[i + d:i + d + WINDOW]) for i in range(n)], collections.defaultdict(list)
                for i, k in enumerate(keys): where[k].append(i)
                self.sides.append((keys, where))
        return self.sides

    def anchor(self, v):
        """The row of value `v`: its column, `before`, `after`."""
        i, col = self.at[v]
        out = [str(col)]
        for keys, where in self.windows():
            same = where[keys[i]]
            out.append(keys[i] + (f":{same.index(i)}/{len(same)}" if len(same) > 1 else ""))
        return tuple(out)

    def find(self, row):
        """The value of a row, or `None`, and whether both sides find it."""
        found = []
        for side, (_, where) in zip(row[1:], self.windows()):
            k, _, r = side.partition(":")
            i, n = map(int, r.split("/")) if r else (0, 1)
            if len(where.get(k, ())) == n: found.append(where[k][i])
        if len(set(found)) != 1: return None, False
        i, col = found[0], int(row[0])
        v = self.places[i][col] if col < len(self.places[i]) else None
        return (v, len(found) == 2) if self.at.get(v) == (i, col) else (None, False)


def bodies(dump):
    """The core functions by stable name, from `guest-core --dump` or `dump`, its saved output."""
    if dump is None:
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "dump")
            subprocess.run([os.path.join(".lake", "build", "bin", "guest-core"), "--dump", path], check=True)
            return bodies(path)
    with open(dump, encoding="utf-8") as h:
        text = {}
        for line in h:
            if line.startswith("## "): cur = text[line.split()[1]] = []
            else: cur.append(line.rstrip("\n"))
    callees = {int(re.match(r'def #(\d+)', t[0]).group(1)): f for f, t in text.items()}
    return {f: Body(t, callees) for f, t in text.items()}


def read_rows():
    """`names.tsv`: function, name, row."""
    out = {}
    with open(TSV, encoding="utf-8") as h:
        for line in h:
            if not line.startswith("#"):
                f, n, *row = line.rstrip("\n").split("\t")
                out.setdefault(f, {})[n] = tuple(row)
    return out


def rows_text(rows):
    return TSV_HEAD + "".join("\t".join((f, n) + r) + "\n" for f in sorted(rows) for n, r in sorted(rows[f].items()))


def members(key, fs):
    """The functions `key` cites: itself, or a family's (`f__L`, `f__L_loop0`)."""
    m = re.fullmatch(r'(.*)__L((?:_.*)?)', key)
    if not m: return [f for f in (key,) if f in fs]
    return sorted(f for f in fs if re.fullmatch(re.escape(m.group(1)) + r'__L\d+(?:_L\d+)*' + re.escape(m.group(2)), f))


def statement(body, values, n):
    """The position `pos%` gives the name `n`."""
    if n == "ret": return body.ret
    if n in values: return body.stmt[body.at[values[n]][0]]
    # `NAME+d`: the statement `d` past `NAME`'s, every one between naming no new value
    m = re.fullmatch(r'(.+)\+(\d+)', n)
    if not m or m.group(1) not in values: return None
    b, d = body.stmt[body.at[values[m.group(1)]][0]], int(m.group(2))
    return None if any(b + e in body.new for e in range(1, d + 1)) else b + d


def render(f, rows):
    body = []
    for ns in ("V", "F", "S"):
        ent = sorted((n, i) for (k, n), i in rows.items() if k == ns)
        if ent:
            g = f
            body.append(f"namespace {ns}\n" + "".join(f"abbrev «{g}/{n}» : Nat := {i}\n" for n, i in ent) + f"end {ns}\n")
    return (f"/-\n  LeanVM.Guest.Data.ValNames.{f}\n\n  Generated by `scripts/val-names/gen.py`; do not edit.\n"
            f"  The values and statements of `{f}` the proofs cite by name (`val%`, `pos%`).\n-/\n\nmodule\n\n"
            "namespace LeanVM.Guest.Data.ValNames\n\n@[expose] public section\n\n" + "\n".join(body) +
            "\nend\nend LeanVM.Guest.Data.ValNames\n")


def give_name(rows, fs, c, key, n, v):
    """`rows` with `n` the name of value `v` of the functions `key` cites."""
    ms = members(key, fs)
    if not ms or any(v not in fs[f].at for f in ms): sys.exit(f"val-names: no value {v} of {key}")
    # `pos% f "NAME+d"` cites `NAME`
    if not any(n in (x, re.sub(r'\+\d+$', '', x) if kind == "S" else x) and set(members(k, fs)) & set(ms)
               for k, cs in c.items() for kind, x in cs):
        sys.exit(f"val-names: nothing cites {n} of {key}: cite it first")
    for f in ms: rows.setdefault(f, {})[n] = fs[f].anchor(v)


def written():
    """The numerals of the files on disk: by file, namespace and name."""
    out = {}
    for x in os.listdir(OUT) if os.path.isdir(OUT) else []:
        with open(os.path.join(OUT, x), encoding="utf-8") as h:
            for line in h:
                if line.startswith("namespace "): ns = line.split()[1]
                elif m := re.match(r"abbrev «[^/]*/(.*)» : Nat := (\d+)$", line):
                    out[x[:-5], ns, m.group(1)] = int(m.group(2))
    return out


def main():
    check = "--check" in sys.argv
    dump = sys.argv[sys.argv.index("--dump") + 1] if "--dump" in sys.argv else None
    old, before = read_rows(), written()
    # the compiled guest's functions, read by the guest-core executable while the citations are scanned
    with concurrent.futures.ThreadPoolExecutor(1) as pool:
        future = pool.submit(bodies, dump)
        c = cited()
        fs = future.result()
    if "--name" in sys.argv:
        key, n, v = sys.argv[sys.argv.index("--name") + 1:][:3]
        give_name(old, fs, c, key, n, int(v))
    old = {f: rs for f, rs in old.items() if f in fs}
    # a family's member without a row takes the value the others' rows find in it, when it is one
    for f, cs in c.items():
        for k, n in cs:
            ms = members(f, fs) if k == "F" else []
            rows = {old[g][n] for g in ms if n in old.get(g, {})}
            for g in ms:
                if n not in old.get(g, {}):
                    vs = {fs[g].find(r)[0] for r in rows} - {None}
                    if len(vs) == 1: old.setdefault(g, {})[n] = fs[g].anchor(vs.pop())
    found = {f: {n: fs[f].find(r) for n, r in rs.items()} for f, rs in old.items()}
    values = {f: {n: v for n, (v, _) in rs.items() if v is not None} for f, rs in found.items()}
    bad, files, used = [], {}, {}
    for f, cs in sorted(c.items()):
        rows, ms = {}, members(f, fs)
        for (k, n), ps in sorted(cs.items()):
            for g in ms: used.setdefault(g, set()).update({n, re.sub(r'\+\d+$', '', n)} if k == "S" else {n})
            if k == "S": nums = {statement(fs[g], values.get(g, {}), n) for g in ms}
            else: nums = {values.get(g, {}).get(n) for g in ms}
            i = nums.pop() if len(nums) == 1 else None
            if i is None:
                what = {"V": "no value", "S": "no statement", "F": f"not one value of every member ({len(ms)}):"}[k]
                bad.append(f"{f}: {what} {n}, cited in {', '.join(sorted(ps))}")
            else:
                rows[(k, n)] = i
        moved = [f"{n} {before[f, k, n]} -> {i}" for (k, n), i in rows.items() if before.get((f, k, n), i) != i]
        if moved: print(f"val-names: {f}: other numbers: {', '.join(moved)}")
        files[os.path.join(OUT, f + ".lean")] = render(f, rows)
    # a row one side alone finds may be found wrong: it stays, for the edit undone to find its name again
    accept = "--accept" in sys.argv
    sure = {f: {n for n, (v, both) in rs.items() if v is not None and (both or accept)} for f, rs in found.items()}
    new = {f: {n: fs[f].anchor(values[f][n]) if n in sure[f] else r for n, r in rs.items() if n in used.get(f, ())}
           for f, rs in old.items()}
    for f, rs in sorted(new.items()):
        ns = [f"{n} ({values[f][n]})" for n in sorted(rs) if n in values[f] and n not in sure[f]]
        if ns: bad.append(f"{f}: one side alone finds, check them, then --accept: {', '.join(ns)}")
    files[TSV] = rows_text(new)
    # every cited function's file is written from the IR, its names that resolve; a stale citation or a name one side
    # alone finds is reported after, failing the run (or, under `--keep-going`, listed), so the modules citing only
    # current names still build
    existing = [os.path.join(OUT, x) for x in (os.listdir(OUT) if os.path.isdir(OUT) else [])]
    stale = genfiles.sync(files, existing, check)
    if not check:
        print(f"val-names: {sum(len(r) for r in c.values())} names of {len(files) - 1} functions, {len(stale)} written or removed")
    if bad and not genfiles.keeping():
        print("\n".join(bad), file=sys.stderr)
        return 1
    for b in bad:
        genfiles.keep_going("val-names: " + b)
    genfiles.fail_if_stale(stale, check)
    return 0

if __name__ == "__main__":
    sys.exit(main())

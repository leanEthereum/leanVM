"""A function's Fiat-Shamir permutations as chains, read off its core IR (`scripts/coredata.py`).

`B1/Fs/PermChainKeccak.lean` states a body's `fs_perm` `KECCAK`s (flags `fsFlags`, immediate `0`, nine message
cells, three written words) as chains of `PermSpec`s: each permutation's waiting scalars (pairs of a scalar's cell and
its tag cell, whose constant is the scalar's tag), its zero cells, its token, its challenge cell, its second cell and
its next token; a chain's permutations linked by their tokens, its first one continuing a token from outside (a
parameter, a load, a callee's return). `chains` reads them, with the spine's constants their cells read (`need`).
"""
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import coredata  # noqa: E402

DATA = Path("LeanVM/Guest/Data")
# `fsFlags`: a Fiat-Shamir permutation's flags as the core IR prints them
FS = "w0 := true, w1 := true, more := true, cont := true"
KECCAK = re.compile(r"\.keccak \[([^\]]*)\] \(\.n (\d+)\) \[([^\]]*)\] (\d+) \(\.ofBits \{([^}]*)\}\)")
CONST = re.compile(r"\.const \(\.n (\d+)\) \(word (\d+) (\d+)\)")
COPY = re.compile(r"\.copy \(\.n (\d+)\) \(\.n (\d+)\)")
BLOCK = re.compile(r"^noncomputable def (\w+) : List Core\.Stmt := ([^\n]*)\n", re.M)
SPINE_CONST = re.compile(r"^  \.atom \(\.const \(\.n (\d+)\) \(word (\d+) (\d+)\)\)", re.M)


def nums(s):
    return [int(x) for x in re.findall(r"\.n (\d+)", s)]


class Fn:
    """Function `key`'s core IR: its text, its blocks (a block of statements a branch, a chunk or the body names) and
    its constants and copies."""

    def __init__(self, key):
        self.key = key
        self.text = coredata.fn_text(DATA, key)
        if not self.text:
            sys.exit(f"keccak-exact: no core function {key}")
        self.starts = {m.group(1): (m.start(), m.group(2)) for m in BLOCK.finditer(self.text)}
        self.consts = {}
        for m in CONST.finditer(self.text):
            self.consts.setdefault(int(m.group(1)), []).append((int(m.group(2)), int(m.group(3))))
        self.copies = {int(a): int(b) for a, b in COPY.findall(self.text)}

    def block(self, name):
        """Block `name`'s text, from its definition to the next one."""
        i = self.starts[name][0]
        j = min([s for s, _ in self.starts.values() if s > i] + [self.text.find("\nnoncomputable def core ", i)])
        return self.text[i:j]

    def spine(self):
        """The body's top-level blocks in order: its chunks when it is `Core.flatR` of them, else the body."""
        m = re.match(r"Core\.flatR \[([^\]]*)\]", self.starts["body"][1])
        return [c.strip() for c in m.group(1).split(",")] if m else ["body"]

    def top(self):
        """The body's top-level statements, each the text from its first line (indented two spaces) on."""
        out = []
        for b in self.spine():
            for line in self.block(b).split("\n")[1:]:
                if re.match(r"  \S", line):
                    out.append(line)
                elif out and line.startswith("   "):
                    out[-1] += "\n" + line
        return out

    def tag(self, v, ext):
        """The tag a message cell holds: its constant `(hi, lo)`, a copy of a parameter of `ext`'s, or `None`."""
        c = self.consts.get(v, [])
        if len(c) > 1:
            sys.exit(f"keccak-exact: {self.key}: value {v} is set to several constants")
        if c:
            return c[0]
        if self.copies.get(v) in ext:
            return (0, ext[self.copies[v]])
        return None


def specs(fn, text, ext, other):
    """The Fiat-Shamir permutations of `text`, in order; with `other`, a `KECCAK` with other flags is left out."""
    out = []
    for m in KECCAK.finditer(text):
        msgs, tok, outs = nums(m.group(1)), int(m.group(2)), nums(m.group(3))
        if m.group(5).strip() != FS:
            if other:
                continue
            sys.exit(f"keccak-exact: {fn.key}: a KECCAK that is not a Fiat-Shamir permutation: {m.group(0)}")
        if m.group(4) != "0" or len(msgs) != 9 or len(outs) != 3:
            sys.exit(f"keccak-exact: {fn.key}: a Fiat-Shamir KECCAK of another shape: {m.group(0)}")
        cells = []
        while len(cells) < 4:
            t = fn.tag(msgs[2 * len(cells) + 1], ext)
            if t is None or t[0] != 0 or t[1] == 0:
                break
            cells.append((msgs[2 * len(cells)], msgs[2 * len(cells) + 1], t[1]))
        zs = msgs[2 * len(cells):]
        for z in zs:
            if fn.tag(z, ext) != (0, 0):
                sys.exit(f"keccak-exact: {fn.key}: message cell {z} after the scalars is not zero: {m.group(0)}")
        out.append(dict(cells=cells, zs=zs, tok=tok, c=outs[0], d=outs[1], t=outs[2]))
    return out


def link(fn, ps):
    """The permutations `ps` as chains: each one continuing the token another writes follows it."""
    byout = {p["t"]: k for k, p in enumerate(ps)}
    succ = {}
    for k, p in enumerate(ps):
        if p["tok"] in byout:
            if byout[p["tok"]] in succ:
                sys.exit(f"keccak-exact: {fn.key}: two permutations continue one token")
            succ[byout[p["tok"]]] = k
    chains = []
    for h in (k for k, p in enumerate(ps) if p["tok"] not in byout):
        c = [h]
        while c[-1] in succ:
            c.append(succ[c[-1]])
        chains.append([ps[k] for k in c])
    if sum(map(len, chains)) != len(ps):
        sys.exit(f"keccak-exact: {fn.key}: permutations in a cycle of tokens")
    return chains


def chains(fn, block=None, ext=None, other=False):
    """`fn`'s permutation chains, those of `block` alone when given, and the spine's constants their cells read
    (`None` for an arm's block, whose constants its caller's check takes from the spine): `(chains, need)`."""
    ext = ext or {}
    ps = specs(fn, fn.block(block) if block else fn.text, ext, other)
    cs = link(fn, ps)
    if block not in (None, "body"):
        return cs, None
    used = {b for p in ps for _, b, _ in p["cells"] if b in fn.consts} | {z for p in ps for z in p["zs"]}
    need = []
    for b in fn.spine():
        for m in SPINE_CONST.finditer(fn.block(b)):
            v = int(m.group(1))
            if v in used and v not in [n[0] for n in need]:
                need.append((v, int(m.group(2)), int(m.group(3))))
    if len(need) != len(used):
        missing = sorted(used - {n[0] for n in need})
        sys.exit(f"keccak-exact: {fn.key}: constants its permutations read that are not on its spine: {missing}")
    return cs, need


def arm_ite(fn):
    """The body's one top-level branch whose arms are blocks: its index, condition and arms' block names."""
    hits = []
    for i, s in enumerate(fn.top()):
        m = re.match(r"  \.ite \(\.n (\d+)\) (\w+) (\w+)(?: ::|,|\])?$", s)
        if m:
            hits.append((i, int(m.group(1)), m.group(2), m.group(3)))
    if len(hits) != 1:
        sys.exit(f"keccak-exact: {fn.key}: {len(hits)} top-level branches on blocks, not one")
    return hits[0]

"""A function's Fiat-Shamir permutations as chains, read off its core IR (`scripts/coredata.py`, parsed by
`bridge-cert/data.py`).

`B1/Fs/PermChainKeccak.lean` states a body's `fs_perm` `KECCAK`s (flags `fsFlags`, immediate `0`, nine message
cells, three written words) as chains of `PermSpec`s: each permutation's waiting scalars (pairs of a scalar's cell and
its tag cell, whose constant is the scalar's tag), its zero cells, its token, its challenge cell, its second cell and
its next token; a chain's permutations linked by their tokens, its first one continuing a token from outside (a
parameter, a load, a callee's return). `chains` reads them, with the spine's constants their cells read (`need`).
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "bridge-cert"))
import coredata  # noqa: E402
import data as BD  # noqa: E402

DATA = Path("LeanVM/Guest/Data")
# `fsFlags`: a Fiat-Shamir permutation's flags
FS = BD.kf(w0=True, w1=True, more=True, cont=True)


class Fn:
    """Function `key`'s core IR: its blocks (a block of statements a branch, a chunk or the body names), each one's
    atoms, and its constants and copies."""

    def __init__(self, key):
        self.key = key
        text = coredata.fn_text(DATA, key)
        if not text:
            sys.exit(f"keccak-exact: no core function {key}")
        text = text[text.index("namespace core"):]
        self.terms = BD.defs(text)
        self.parsed = {}
        # the blocks in their definitions' order
        self.blocks = [m.group(1) for m in BD.DEF.finditer(text) if m.group(2) == "List Core.Stmt"]
        self.consts, self.copies = {}, {}
        for a in (a for b in self.blocks for a in self.atoms(b)):
            if a[0] == "const":
                self.consts.setdefault(a[1], []).append(a[2])
            elif a[0] == "copy":
                self.copies[a[1]] = a[2]

    def env(self, name):
        if name not in self.parsed:
            self.parsed[name] = BD.parse(self.terms[name])
        return self.parsed[name]

    def atoms(self, name):
        """Block `name`'s atoms in its text's order: those of the blocks written in it, not of the blocks it names (each
        its own definition)."""
        def block(e):
            if e[0] == "id":
                return []
            if e[0] == "++":
                return [a for x in e[1] for a in block(x)]
            if e[0] == "app" and e[1] == ("id", "Core.flatR"):
                return [a for x in e[2][0][1] for a in block(x)]
            return [a for s in e[1] for a in stmt(s)]

        def stmt(s):
            h, a = BD.head(s)
            if h == ".atom":
                return [BD.core_atom(a[0], self.env)]
            if h == ".ite":
                return block(a[1]) + block(a[2])
            if h == ".match_" and a[1][0] == "list":
                return [x for arm in a[1][1] for x in block(arm)]
            return []
        return block(self.env(name))

    def top(self):
        """The body's top-level statements, as terms (its chunks' when it is `Core.flatR` of them)."""
        return BD.as_list(self.env("body"), self.env)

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


def specs(fn, atoms, ext, other):
    """The Fiat-Shamir permutations among `atoms`, in order; with `other`, a `KECCAK` with other flags is left out."""
    out = []
    for a in atoms:
        if a[0] != "keccak":
            continue
        msgs, tok, outs, imm, f = a[1:]
        if f != FS:
            if other:
                continue
            sys.exit(f"keccak-exact: {fn.key}: a KECCAK that is not a Fiat-Shamir permutation: {a}")
        if imm != 0 or len(msgs) != 9 or len(outs) != 3:
            sys.exit(f"keccak-exact: {fn.key}: a Fiat-Shamir KECCAK of another shape: {a}")
        cells = []
        while len(cells) < 4:
            t = fn.tag(msgs[2 * len(cells) + 1], ext)
            if t is None or t[0] != 0 or t[1] == 0:
                break
            cells.append((msgs[2 * len(cells)], msgs[2 * len(cells) + 1], t[1]))
        zs = msgs[2 * len(cells):]
        for z in zs:
            if fn.tag(z, ext) != (0, 0):
                sys.exit(f"keccak-exact: {fn.key}: message cell {z} after the scalars is not zero: {a}")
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
    ps = specs(fn, fn.atoms(block) if block else [a for b in fn.blocks for a in fn.atoms(b)], ext, other)
    cs = link(fn, ps)
    if block not in (None, "body"):
        return cs, None
    used = {b for p in ps for _, b, _ in p["cells"] if b in fn.consts} | {z for p in ps for z in p["zs"]}
    need = []
    for s in fn.top():
        h, a = BD.head(s)
        x = BD.core_atom(a[0], fn.env) if h == ".atom" else None
        if x and x[0] == "const" and x[1] in used and x[1] not in [n[0] for n in need]:
            need.append((x[1],) + x[2])
    if len(need) != len(used):
        missing = sorted(used - {n[0] for n in need})
        sys.exit(f"keccak-exact: {fn.key}: constants its permutations read that are not on its spine: {missing}")
    return cs, need


def arm_ite(fn):
    """The body's one top-level branch whose arms are blocks: its index, condition and arms' block names."""
    hits = []
    for i, s in enumerate(fn.top()):
        h, a = BD.head(s)
        if h == ".ite" and a[1][0] == "id" and a[2][0] == "id":
            hits.append((i, BD.val(a[0]), a[1][1], a[2][1]))
    if len(hits) != 1:
        sys.exit(f"keccak-exact: {fn.key}: {len(hits)} top-level branches on blocks, not one")
    return hits[0]

"""The hints of the one-pass check of a body's named values (`Res.namePassB`): the window `[w0, w1)` of the values a
branch's arms all name and a later check reads, the values `ks` whose being nonzero a back-solved product needs, and
those of them known at the start, `K`. The pass is mirrored here (`Pass`), and `hints` runs it with the hints found.
Usage: python3 -I scripts/core-mode/namepass.py [NAME...] (each named function's hints, by stable name; none: every
function's with hints)"""
import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from compiled import BD  # noqa: E402


# ---- the names an atom gives (`Memory.atomNames`, `atomUses`, `hintUses`, `destUses`)

def dest_uses(d):
    return list(d[1]) if d[0] == 'stack' else [d[1]]


def hint_uses(h):
    k = h[0]
    if k == 'witness':
        return dest_uses(h[2])
    if k == 'bits':
        return [h[1]] + dest_uses(h[4])
    if k == 'bitsExp':
        return [h[1]] + dest_uses(h[3])
    if k == 'digitsExp':
        return [h[1]] + ([h[6]] if h[6] is not None else []) + dest_uses(h[7])
    if k == 'windowsExp':
        return [h[1]] + dest_uses(h[5])
    if k == 'limbs':
        return [h[1]] + list(h[2])
    if k == 'log2Ceil':
        return [h[4]] + dest_uses(h[1])
    if k in ('inverse', 'allocDyn'):
        return [h[1], h[2]]
    if k == 'alloc':
        return [h[1]]
    raise ValueError(h)


def atom_names(a):
    k = a[0]
    if k == 'frameAddr':
        return [a[1]]
    if k == 'hint':
        return [a[1][1]] if a[1][0] == 'allocDyn' else hint_uses(a[1])
    if k == 'const':
        return [a[1]]
    if k in ('add', 'mul', 'assertNe'):
        return [a[1], a[2], a[3]]
    if k in ('copy', 'load', 'assertEq', 'assertInK'):
        return [a[1], a[2]]
    if k == 'rangeCheck':
        return [a[1], a[2], a[5]]
    if k == 'keccak':
        return list(a[1]) + list(a[2])
    if k == 'touch':
        return [a[2]]
    raise ValueError(a)


def names(a):
    """The values an atom's step names (`Res.nmAtom`)."""
    return list(a[2]) if a[0] == 'keccak' else atom_names(a)


class Pass:
    """`Res.nmL` from the parameters `params` and the nonzero values `K`, window `win`. The checks that fail are
    collected: `need`, the values not named, `loads`, the loads of a value not named (each a designated read, or a
    failure), `used`, the nonzero values read."""

    def __init__(self, win, K):
        self.win, self.need, self.loads, self.used, self.why = win, set(), [], set(), {i: () for i in K}

    def has(self, S, i):
        seg, X = S
        while seg:
            (lo, hi), seg = seg
            if lo <= i:
                if i < hi:
                    return True
                break
        return i in X

    def add(self, S, i):
        (((lo, hi), seg), X) = S
        if self.win[0] <= i < self.win[1]:
            X = X | {i}
        if i < hi:
            return ((lo, hi), seg), X
        return (((lo, i + 1), seg) if i == hi else ((i, i + 1), ((lo, hi), seg))), X

    def adds(self, S, vs):
        for v in vs:
            S = self.add(S, v)
        return S

    def atom(self, S, K, a):
        if a[0] == 'const' and (a[2][0] != 0 or a[2][1] != 0):
            K = K | {a[1]}
            self.why.setdefault(a[1], ())
        elif a[0] == 'mul':
            d, x, y = a[1:]
            for p, q in ((x, y), (y, x)):
                if not self.has(S, p):
                    e = [v for v in (q, d) if v in K]
                    if e:
                        self.used.add(e[0])
                    else:
                        self.need.add(p)
            if d in K:
                for v in (x, y):
                    self.why.setdefault(v, (d,))
                K = K | {x, y}
            elif x in K and y in K:
                self.why.setdefault(d, (x, y))
                K = K | {d}
        elif a[0] == 'load' and not self.has(S, a[1]):
            self.loads.append(tuple(a[1:]))
        return self.adds(S, names(a)), K

    def branch(self, S, K, arms):
        seg, X = S
        t, m = seg[0][1], None
        for a in arms:
            (s, x), _ = self.block((((t, t), seg), X), K, a)
            t, m = s[0][1], x if m is None else m & x
        return (((t, t), seg), X if m is None else m), K

    def block(self, S, K, ss):
        for s in ss:
            k = s[0]
            if k == 'a':
                S, K = self.atom(S, K, s[1])
            elif k == 'ite':
                S, K = self.branch(self.add(S, s[1]), K, [s[2], s[3]])
            elif k == 'match':
                S, K = self.branch(S, K, s[2])
            elif k == 'call':
                S = self.adds(S, list(s[2]) + list(s[3]))
            elif k == 'callIf':
                S = self.adds(S, [s[1]] + list(s[3]))
            elif k == 'dispatch':
                S = self.adds(S, list(s[3]) + list(s[4]))
            elif k != 'ret':
                raise ValueError(s)
        return S, K

    def nonzero(self):
        """The nonzero values read, with those each follows from (`Res.mulNzAtom`), in decreasing order."""
        out, todo = set(), list(self.used)
        while todo:
            v = todo.pop()
            if v not in out:
                out.add(v)
                todo += self.why[v]
        return sorted(out, reverse=True)


def atoms(ss):
    n = 0
    for s in ss:
        if s[0] == 'a':
            n += 1
        elif s[0] == 'ite':
            n += atoms(s[2]) + atoms(s[3])
        elif s[0] == 'match':
            n += sum(atoms(a) for a in s[2])
    return n


def atoms_of(key):
    """The atoms of the function of stable name `key`."""
    return atoms(BD.core_fn(BD.core_texts()[key])[1])


def nz_of(key):
    """`EndExec.nzOf`: the registry's nonzero values of the function of stable name `key` (`FnReg.nzs`) and the
    region (`.n 1`) of a gap walk's last step, `child_claim_list_mono_last__L{k}_L{cells}` (every list's `monoLast`). A function's `nzs` is read from its `Data.lean` (`fnrules.lean_def`),
    or, where that is no literal `lean_def` reads, by its rule file's hook `nzs(key)`, which reads the values off the
    bodies."""
    import glob
    import fnrules
    import re
    out = []
    for p in sorted(glob.glob(os.path.join(fnrules.OWNDIR, '*', 'Data.lean'))):
        if re.search(r'^def nzs\b', open(p, encoding='utf-8').read(), re.M):
            f = os.path.basename(os.path.dirname(p))
            hook = getattr(fnrules.MODS.get(f), 'nzs', None)
            if callable(hook):
                out += hook(key) or []
            else:
                out += [v for g, v in fnrules.lean_def(f, 'Data', 'nzs') if g == key]
    if key in fnrules.shapes('child_claim_list_mono_last'):
        out.append(1)
    return out


def hints(key):
    """`(w0, w1, ks, K)` of the function of stable name `key`."""
    params, body, _ = BD.core_fn(BD.core_texts()[key])
    nz = nz_of(key)

    def run(win):
        p = Pass(win, nz)
        p.block(p.adds((((0, 0), None), frozenset()), params), frozenset(nz), body)
        return p
    # the loads that fail with every index in the window are reads
    top, win = run((0, 1 << 60)), (0, 0)
    assert not top.need, (key, top.need)
    reads, need = set(top.loads), set()
    while True:
        p = run(win)
        more = p.need | {x[0] for x in p.loads if x not in reads}
        if not more:
            ks = p.nonzero()
            return win[0], win[1], ks, sorted(set(nz) & set(ks))
        assert not more <= need, (key, more)
        need |= more
        win = min(need), max(need) + 1


def cuts(key, h, size):
    """The cuts of the walk of the function `key` with the hints `h` in pieces of at least `size` atoms:
    `[(n, state)]`, each piece's statements but the last one's and the state after it (`Res.nmL_cut`, `Res.NSt`)."""
    w0, w1, ks, K = h
    params, body, _ = BD.core_fn(BD.core_texts()[key])
    p, out, n, c = Pass((w0, w1), K), [], 0, 0
    S, nz = p.adds((((0, 0), None), frozenset()), params), frozenset(K)
    for i, s in enumerate(body):
        S, new = p.block(S, nz, [s])
        # `kAdd` conses the listed ones; only a statement at the top adds any
        K = [v for v in reversed(names(s[1])) if v in new - nz and v in ks] + K if new != nz else K
        nz, n, c = new, n + 1, c + atoms([s])
        if c >= size and i + 1 < len(body):
            (r, seg), X = S
            rs = []
            while seg:
                q, seg = seg
                rs.append(q)
            out.append((n, f'(.mk {r[0]} {r[1]} {rs} {sum(1 << i - w0 for i in X)} {K})'))
            n = c = 0
    return out


def main(argv):
    for key in argv or sorted(BD.core_texts()):
        h = hints(key)
        if argv or any(h):
            print(key, *h)


if __name__ == '__main__':
    main(sys.argv[1:])

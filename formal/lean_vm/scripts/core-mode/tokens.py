"""The functions' tokens for the frame walk (`frame.py`, `CoreMode.TSig`): each function's entry cells passed a `KECCAK`
token (`tin`) and return cells returning one (`tout`), its token oracle (`OT`: the offsets of its pairing's reads
that load a token) and token stores (`ST`: its pairing's stores of a frame cell holding a token), inferred together over every function on the core route to a fixpoint (`infer`):

* a `KECCAK` continuing a token in a cell the walk does not know to hold one: an entry cell is passed one; a cell a read
  of the pairing's oracle loaded (directly, or through a store and a load of the same heap cell) makes that read a
  token load; a cell a callee returned makes every callee of the call return a token there;
* a return cell holding a token is returned one, and a callee whose caller needs a token in a return cell its walk
  knows written traces that cell back the same way;
* at a table call every callee returns a token in each cell any of them returns one in;
* a cell passed to a callee where it takes a token traces back the same way, and a callee passed a token where it
  takes a word takes a token there.

`frame_gen.py` reads the result (`infer`), writes `Fn.«k».tsig` and `Fn.«k».pairOT` (`Pack/Tokens.lean`) and walks
each function told its tokens, its callees' and its token oracle, the pairing's oracle less the token loads.
Usage: python3 -I scripts/core-mode/tokens.py (prints the result)"""
import os, sys, collections
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.append(os.path.join(HERE, '..'))
import frame as FR  # noqa: E402
import frame_data as FD  # noqa: E402
import frame_run as RUN  # noqa: E402

# the fixpoint's bound: each round only grows the sets
ROUNDS = 30


class IW(FR.Walk):
    """The walk, recording where a cell's word comes from: `why[c]` (frame cell) and `whyq[(q, o)]` (the cell `o`
    past frame cell `q`'s word), `('O', i)` a read of the oracle at offset `i`, `('R', pcs, o)` callees' return cell."""

    def __init__(self, *a, inf=None, name=None, **k):
        super().__init__(*a, **k)
        self.inf = inf; self.name = name; self.why = {}; self.whyq = {}

    def trace(self, wy):
        if not wy: return
        if wy[0] == 'O': self.inf.ot[self.name].add(wy[1])
        elif wy[0] == 'R':
            for pc in wy[1]: self.inf.needout[pc].add(wy[2])

    def stepOp(self, i, A, op, a):
        if op == 'keccak':
            k, _ = FR.keccakTok(a[8], a[9], a[11])
            if k is not None and k not in A.tk:
                if k in self.sig[0] and k not in self.tsig[0]: self.inf.tin[self.entry].add(k)
                else: self.trace(self.why.get(k))
        if op == 'deref' and a[3] == '.cell':
            p, o, c, _ = a
            w0, t0, q0 = c in A.w, c in A.tk, (p, o) in A.hq
            if i in self.S and t0:
                # a store of a frame cell holding a token: a token store
                self.inf.st[self.name].add(i); self.ST.add(i)
            super().stepOp(i, A, op, a)
            if w0:
                if c in self.why: self.whyq[(p, o)] = self.why[c]
            elif t0: pass
            elif q0:
                if (p, o) in self.whyq: self.why[c] = self.whyq[(p, o)]
            elif i in self.O and c in A.w:
                self.why[c] = ('O', i)
            return
        super().stepOp(i, A, op, a)

    def exit(self, i, A, kind, succ, od, of):
        inf = self.inf
        if kind[0] == 'ret':
            for o in self.sig[2]:
                if o in A.tk: inf.tout[self.entry].add(o)
                elif o in A.w and o in inf.needout[self.entry]: self.trace(self.why.get(o))
            return super().exit(i, A, kind, succ, od, of)
        if kind[0] == 'call':
            _, pt, q, r = kind
            if pt[0] == 'gp': pcs = [pt[1]] if pt[1] < 2 ** 30 else []
            elif pt[0] == 'cell':
                kk = self.tgt[0].get(i)
                pcs = self.tgt[2].get(kk) or [] if kk is not None else []
            else: pcs = []
            anyt = set().union(*(inf.tout[pc] for pc in pcs)) if pcs else set()
            for pc in pcs:
                inf.needout[pc] |= anyt
                G = self.sigs.get(pc)
                if G is None: continue
                for o in G[0]:
                    if (q, o) in A.hk: inf.tin[pc].add(o)
                for o in inf.tin[pc]:
                    if (q, o) not in A.hk and (q, o) in A.hq: self.trace(self.whyq.get((q, o)))
            x = super().exit(i, A, kind, succ, od, of)
            for o in (set.intersection(*(set(self.sigs[pc][2]) for pc in pcs if pc in self.sigs))
                      if pcs and all(pc in self.sigs for pc in pcs) else ()):
                self.whyq[(q, o)] = ('R', tuple(pcs), o)
            return x
        if kind[0] == 'jump':
            _, pt, ft = kind
            if ft[0] == 'fpg' and pt == ('gp', self.entry) and ft[1] < 2 ** 30:
                for o in self.sig[0]:
                    if ft[1] + o in A.tk: inf.tin[self.entry].add(o)
        return super().exit(i, A, kind, succ, od, of)


class Inf:
    def __init__(self):
        self.tin = collections.defaultdict(set)
        self.tout = collections.defaultdict(set)
        self.ot = collections.defaultdict(set)
        self.st = collections.defaultdict(set)
        self.needout = collections.defaultdict(set)

    def size(self):
        return tuple(sum(len(v) for v in d.values()) for d in (self.tin, self.tout, self.ot, self.st, self.needout))

    def tsig(self, pc):
        return (tuple(sorted(self.tin[pc])), tuple(sorted(self.tout[pc])))

    def tsigs(self):
        return {pc: self.tsig(pc) for pc in set(self.tin) | set(self.tout) if self.tin[pc] or self.tout[pc]}

    def sigsT(self, fsig):
        """The frame signatures `fsig` less their token cells (`frame.sigT`)."""
        ts = self.tsigs()
        return {pc: FR.sigT(G, ts[pc]) if pc in ts else G for pc, G in fsig.items()}


def walk_of(D, n, rt, I, nzr, need, cls=FR.Walk, **kw):
    """Function `n`'s walk told its tokens, its callees' and its token oracle (`I`'s; `rt` its route entry)."""
    f = D['fns'][n]
    O_, S_ = set(rt['O']), set(rt['S'])
    F, entry, ln, sig, tgt, _ = RUN.inputs(D, n, nzr)
    OT = set(I.ot.get(n, ()))
    return cls(F, entry, ln, FR.sigT(sig, I.tsig(entry)), I.sigsT(D['fsig']), f['hints'], nzr, tgt, O_ - OT,
               D['halt'], need=need, S=S_, tsig=I.tsig(entry), tsigs=I.tsigs(), OT=OT, ST=set(I.st.get(n, ())), **kw)


def _infer(names, R, seed=None):
    D = FD.load()
    inf = Inf()
    for n, s in (seed or {}).items(): inf.ot[n] |= s
    for _ in range(ROUNDS):
        before = inf.size()
        for n in names:
            w = walk_of(D, n, R[n], inf, {}, lambda *a: True, cls=IW, inf=inf, name=n)
            try:
                w.run(D['fns'][n]['ops'])
            except FR.Fail:
                pass
        if inf.size() == before: break
    return {'tin': {pc: sorted(s) for pc, s in inf.tin.items() if s},
            'tout': {pc: sorted(s) for pc, s in inf.tout.items() if s},
            'ot': {n: sorted(s) for n, s in inf.ot.items() if s},
            'st': {n: sorted(s) for n, s in inf.st.items() if s}}


def infer(names, R):
    """The tokens of the functions `names` (on the route `R`, by name), computed once while what they read is the same
    (`memo.py`): `{'tin': {entry: offsets}, 'tout': {entry: offsets}, 'ot': {name: offsets}}`. The token reads include
    those whose `load` the word certificates witness by a heap entry holding a token (`infer.token_reads`), to a
    fixpoint."""
    import memo
    return memo.cached('tokens', lambda: _close(names, R))


def _close(names, R):
    import infer as I
    seed = collections.defaultdict(set)
    while True:
        T = _infer(names, R, seed)
        new = {n: s - seed[n] for n, s in I.token_reads(T).items() if s - seed[n]}
        if not new:
            return T
        print('tokens: heap token reads', {n: sorted(s) for n, s in new.items()}, flush=True)
        for n, s in new.items(): seed[n] |= s


def of(T):
    """An `Inf` holding the inferred tokens `T` (`infer`'s)."""
    inf = Inf()
    for pc, s in T['tin'].items(): inf.tin[int(pc)] = set(s)
    for pc, s in T['tout'].items(): inf.tout[int(pc)] = set(s)
    for n, s in T['ot'].items(): inf.ot[n] = set(s)
    for n, s in T.get('st', {}).items(): inf.st[n] = set(s)
    return inf


if __name__ == '__main__':
    import route
    import compiled as MG
    R = route.route_sub()
    D = FD.load()
    names = []
    for n, f in D['fns'].items():
        rt = R.get(n) or R.get(f['ns'])
        if rt: R[n] = rt; names.append(n)
    T = infer(sorted(names), R)
    byentry = {D['fns'][n]['entry']: n for n in D['fns']}
    for pc, s in sorted(T['tin'].items(), key=lambda p: int(p[0])): print('tin', byentry.get(int(pc)), s)
    for pc, s in sorted(T['tout'].items(), key=lambda p: int(p[0])): print('tout', byentry.get(int(pc)), s)
    for n, s in sorted(T['ot'].items()): print('OT', n, s)

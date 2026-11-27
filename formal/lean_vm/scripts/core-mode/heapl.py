"""The heap check with calls and loops as local checks (`LeanVM/Guest/CoreMode/HeapL.lean`): each function's log of
rows and its records, from `heapc.py`'s pass.

`heapc.py` runs `heapOkC` step for step. Here the same pass runs with its state's maps and lists tracked: every
entry a statement's check reads that existed before the statement is a row it cites, and every entry the statement
adds is a row it may certify (live from the next position to its block's end, positions in pre-order as
`Guest/Local/Pos.lean` numbers them). Since a statement cites every entry it reads, its check on the view of those
rows (`viewL`) reads what the pass read, so it computes the same entries: the rows it certifies are entries of its
result. Only the rows some later statement cites are written; a statement that cites and certifies nothing and is an
atom reading no cell is passed over (`Rec.skip`).

Usage (from formal/lean_vm): python3 -I scripts/core-mode/heapl.py [--fn NAME] [--stats]
"""
import os
import sys
import collections

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.append(os.path.join(HERE, '..'))
import infer as I  # noqa: E402
import heapc as C  # noqa: E402

FIELDS = ('env', 'sc', 'rs', 'ad', 'sv', 'src', 'pf', 'pr')
LISTS = ('eqs', 'cd', 'dq')

# ---- positions (`Local/Pos.lean`'s `size`)


def size(s):
    if s[0] == 'ite':
        return size_l(s[2]) + size_l(s[3]) + 1
    if s[0] == 'match':
        return sum(size_l(a) for a in s[2]) + 1
    return 1


def size_l(ss):
    return sum(size(s) for s in ss)


def ends_ret(ss):
    return any(s[0] == 'ret' for s in ss)


# ---- the tracked state

LOG = set()          # (field, key) read during the current statement


class TD(dict):
    """A map of the pass's state whose reads of present keys are logged."""
    __slots__ = ('name',)

    def __init__(self, name, *a):
        dict.__init__(self, *a)
        self.name = name

    def __getitem__(self, k):
        v = dict.__getitem__(self, k)
        LOG.add((self.name, k))
        return v

    def get(self, k, d=None):
        if dict.__contains__(self, k):
            LOG.add((self.name, k))
            return dict.__getitem__(self, k)
        return d

    def __contains__(self, k):
        r = dict.__contains__(self, k)
        if r:
            LOG.add((self.name, k))
        return r


class TSt(C.St):
    """`heapc.St` with tracked maps and each entry's row (`rid`: (field, key) or (list, entry) to a row)."""
    __slots__ = ('rid',)

    def __init__(self):
        super().__init__()
        for f in FIELDS:
            setattr(self, f, TD(f))
        self.rid = {}

    def copy(self):
        s = TSt()
        for f in FIELDS:
            setattr(s, f, TD(f, dict.items(getattr(self, f))))
        s.c2s = dict(self.c2s)
        s.n, s.nr, s.nc, s.nt, s.cd, s.eqs, s.dq = self.n, self.nr, self.nc, self.nt, self.cd, self.eqs, self.dq
        s.rid = dict(self.rid)
        return s


def keys_of(st):
    """The state's entries: `(field, key)` of its maps, `(list, entry)` of its lists."""
    out = set()
    for f in FIELDS:
        out.update((f, k) for k in dict.keys(getattr(st, f)))
    for f in LISTS:
        out.update((f, e) for e in getattr(st, f))
    return out


def value(st, e):
    f, k = e
    return dict.__getitem__(getattr(st, f), k) if f in FIELDS else k


# the scans of the state's lists, logging the entry that decides them (`any`) or every entry kept (`filter`)
_eqR = C.eqR


def t_eqV(E, x, y):
    if x == y:
        return True
    for p in E:
        if _eqR(p, x, y) or _eqR((p[1], p[0]), x, y):
            LOG.add(('eqs', p))
            return True
    return False


def t_eqVM(E, x, y):
    if t_eqV(E, x, y):
        return True
    for p in E:
        if C.eqM(p, x, y) or C.eqM((p[1], p[0]), x, y):
            LOG.add(('eqs', p))
            return True
    return False


def t_condSt(mx, j, cd, st):
    for e in cd:
        if e[0] == mx and j < len(e[1]):
            LOG.add(('cd', e))
    return _condSt(mx, j, cd, st)


def t_promoteQ(st, c, m):
    for c2, q in st.dq:
        if c2 == c:
            LOG.add(('dq', (c2, q)))
    _promoteQ(st, c, m)


_condSt, _promoteQ = C.condSt, C.promoteQ


def patch():
    """`heapc.py`'s pass with the tracked state and scans (after the certificates are inferred)."""
    C.eqV, C.eqVM, C.condSt, C.promoteQ = t_eqV, t_eqVM, t_condSt, t_promoteQ
    C.St = TSt


# ---- rows and records

class Row:
    __slots__ = ('ent', 'val', 'lo', 'hi', 'b', 'need', 'num', 'srcs')

    def __init__(self, ent, val, lo, hi, b, srcs=None):
        self.ent, self.val, self.lo, self.hi, self.b, self.srcs = ent, val, lo, hi, b, srcs
        self.need, self.num = False, None


class Walk:
    """The tracked pass over one body: its rows, and per statement (in walk order) its cites and new rows."""

    def __init__(self, P):
        self.P = P
        self.rows = []
        self.recs = []          # [kind, stmt, cites (rows), new rows, ends]

    def new_rows(self, pre, post, lo, hi, b):
        out = []
        for e in sorted(keys_of(post) - pre, key=repr):
            r = Row(e, value(post, e), lo, hi, b)
            self.rows.append(r)
            post.rid[e] = r
            out.append(r)
        return out

    def cites(self, st, pre):
        return [st.rid[e] for e in LOG if e in pre and e in st.rid]

    def check(self, s, st):
        k = s[0]
        if k == 'a':
            self.P.atom(st, s[1])
        elif k == 'call':
            self.P.call(st, s[1], s[2], s[3])
        elif k == 'callIf':
            self.P.callIf(st, s[1], s[2], s[3])
        elif k == 'dispatch':
            self.P.dispatch(st, s[1], s[2], s[3], s[4])
        elif k == 'ret':
            self.P.ret(st, s[1])

    def needs_path(self, s, st):
        """Whether the statement's check fails without its branch conditions (`HL.site`)."""
        X = self.P.X
        saved = X.path
        X.path = []
        try:
            self.check(s, st.copy())
            return False
        except C.Fail:
            return True
        finally:
            X.path = saved

    def step(self, s, st, p, e, b0):
        """A statement but a branch, at `p` in a block ending at `e`: the state after it (in place)."""
        k = s[0]
        path = bool(self.P.X.path) and self.needs_path(s, st)
        pre = keys_of(st)
        LOG.clear()
        self.check(s, st)
        cs = self.cites(st, pre)
        rec = ['st', s, cs, [] if k == 'ret' else self.new_rows(pre, st, p + 1, e, b0), None, path]
        self.recs.append(rec)
        return rec

    def block(self, ss, st, p, e):
        """The block `ss` from position `p`, its end `e`: the state at its end (or `ret`)."""
        b0 = p
        for s in ss:
            k = s[0]
            if k == 'ite':
                c = s[1]
                pre = keys_of(st)
                LOG.clear()
                s0 = C.zeroEq(st.copy(), c)
                ez = p + 1 + size_l(s[2])
                en = ez + size_l(s[3])
                rec = ['br', s, self.cites(st, pre), self.new_rows(pre, s0, p + 1, ez, p + 1), [ez, en]]
                self.recs.append(rec)
                s1 = self.P.under(('zero', c), lambda: self.block(s[2], s0, p + 1, ez))
                s2 = self.P.under(('nonzero', c), lambda: self.block(s[3], st.cnt(s1), ez, en))
                out = C.joinSt([(ends_ret(s[2]), st, s1), (ends_ret(s[3]), st.cnt(s1), s2)], st, s2)
                self.join(st, out, [(ends_ret(s[2]), s1, p + 1, ez), (ends_ret(s[3]), s2, ez, en)], en, e, b0, rec)
                st = out
                p = en
            elif k == 'match':
                bs, cur, q, ends, arms = [], st, p + 1, [], []
                rec = ['br', s, [], [], ends]
                self.recs.append(rec)
                for j, arm in enumerate(s[2]):
                    ea = q + size_l(arm)
                    s1 = self.P.under(('arm', s[1], j), lambda: self.block(arm, cur.copy(), q, ea))
                    bs.append((ends_ret(arm), cur, s1))
                    arms.append((ends_ret(arm), s1, q, ea))
                    ends.append(ea)
                    cur = st.cnt(s1)
                    q = ea
                out = C.joinSt(bs, st, bs[-1][2] if bs else st)
                self.join(st, out, arms, q, e, b0, rec)
                st = out
                p = q
            else:
                self.step(s, st, p, e, b0)
                if k == 'ret':
                    return st
                p += 1
        return st

    def join(self, st, out, arms, lo, e, b0, rec):
        """The entries a join adds: rows whose sources are the arms' entries of the same value (each certified at its
        arm's top level), kept on the branch's record."""
        rec.append([])
        for ent in sorted(keys_of(out) - keys_of(st), key=repr):
            v = value(out, ent)
            srcs = []
            for ret, s1, a0, ea in arms:
                if ret:
                    continue
                src = next((s1.rid[x] for x in sorted(keys_of(s1), key=repr)
                            if x[0] == ent[0] and value(s1, x) == v and x in s1.rid and s1.rid[x].hi == ea
                            and s1.rid[x].b == a0), None)
                assert src is not None, ('join source', ent)
                srcs.append(src)
            r = Row(ent, v, lo, e, b0, srcs)
            self.rows.append(r)
            out.rid[ent] = r
            rec[5].append(r)
        self.recs.append(['jm', rec])


def run(k, H, sigOf, params, body):
    """The tracked pass over `k`'s body: the `Walk`, the entry state's rows."""
    G = H.sig
    X_ = C.X(dict(I.POWS), H, sigOf, params)
    P = C.Pass(X_, sigOf, body)
    W = Walk(P)
    st = TSt()
    m = len(params)
    for i in range(m):
        dict.__setitem__(st.env, i, C.baseC(i))
    ms = C.monos(st.env, params) + [C.baseC(C.GB + j) for j in range(G.ghosts)]
    for p in C.instPP(ms, G.preP):
        st.pushP(p)
    for r in C.instAllR(ms, G.preR):
        st.pushR(r)
    for p in C.instPRL(ms, G.prePR):
        st.pushPR(p)
    loop = bool(G.term)
    if not loop:
        body = dupB(H, body)
    e = size_l(body)
    init = W.new_rows(set(), st, 0, e, 0)
    W.exit, W.tail = e, []
    if not loop:
        W.block(body, st, 0, e)
    else:
        _, c, g, args = body[-2]
        st1 = W.block(body[:-2], st, 0, e)
        LOG.clear()
        pre = keys_of(st1)
        s1 = st1.copy()
        P.callIf(s1, c, g, args)
        P.tail(s1, args, G.term[0][1])
        W.tail = W.cites(st1, pre)
    return W, init


def dupB(H, body):
    return C.dupB(H.dups, body) if H.dups else body


# ---- the functions on the route with calls

def results():
    """The certificates of `callc.py` and `loopcc.py`, kept in `$HEAPL_R` when set (development)."""
    import pickle
    path = os.environ.get('HEAPL_R')
    if path and os.path.exists(path):
        with open(path, 'rb') as f:
            out = pickle.load(f)
    else:
        import callc
        import loopcc
        out = (callc.results()[0], loopcc.results()[0])
        if path:
            with open(path, 'wb') as f:
                pickle.dump(out, f)
    patch()
    return out


def functions(only=None):
    """`(k, arm, H, sigOf, params, body)` of every certificate `heapOkC` checks: bodies with calls, loop helpers, each
    arm of a split."""
    import callc
    import heapwin
    for R in results():
        for k in sorted(R):
            if only and k not in only:
                continue
            H = R[k]['cert']
            sigs = {I.callee(f): h for f, h in R[k]['cs'].items()}
            # `CFun.sigOf`: the function's own name its own signature, the others its callees'
            sigOf = (lambda g, sigs=sigs, k=k, G=H.sig: G if I.callee(g) == k else sigs.get(I.callee(g), C.EMPTY))
            if getattr(H, 'arms', None):
                for r in range(len(H.arms)):
                    with I.at_arm(k, (H.sel, r)):
                        yield k, r, callc.arm_cert(H, r), sigOf, I.CORE[k][0], I.arm_body(k)
            else:
                yield k, None, H, sigOf, I.CORE[k][0], I.CORE[k][1]


def stats(only=None):
    tot = collections.Counter()
    for k, r, H, sigOf, params, body in functions(only):
        W, init = run(k, H, sigOf, params, body)
        cited = collections.Counter()
        for rec in W.recs:
            for x in rec[2]:
                x.need = True
        for x in getattr(W, 'tail', []):
            x.need = True
        need = [x for x in W.rows if x.need]
        joins = [x for x in need if x.srcs is not None]
        ncite = sum(len(rec[2]) for rec in W.recs)
        busy = sum(1 for rec in W.recs if rec[2] or any(x.need for x in rec[3]))
        tot.update(fns=1, stmts=len(W.recs), busy=busy, cites=ncite, rows=len(W.rows), need=len(need), joins=len(joins))
        for x in need:
            cited[x.ent[0]] += 1
        tot.update({'k_' + a: b for a, b in cited.items()})
        if only:
            print(k, r, len(W.recs), 'busy', busy, 'cites', ncite, 'rows', len(W.rows), 'needed', len(need),
                  'joins', len(joins), dict(cited))
    print(dict(tot))


# ---- the local certificate as Lean

def lcell(c):
    return '⟨[' + ', '.join(f'({b}, {e})' for b, e in c[0]) + f'], {c[1]}⟩'


def lprun(r):
    return f'⟨{lcell(r[0])}, {r[1]}, {lcell(r[2])}, {lcell(r[3])}⟩'


def lnums(l):
    return '[' + ', '.join(map(str, l)) + ']'


def larm(a):
    return (f'⟨[{", ".join(map(lcell, a[0]))}], [{", ".join(map(lprun, a[1]))}], '
            f'[{", ".join(f"({lcell(q[0])}, {lnums(q[1])})" for q in a[2])}], '
            f'[{", ".join(f"({lprun(q[0])}, {lnums(q[1])})" for q in a[3])}]⟩')


def lent(e, v):
    f, k = e
    if f == 'sc':
        return f'.sc {k} {lcell(v)}'
    if f == 'rs':
        return f'.rs {k} {lprun(v)}'
    if f == 'pf':
        return f'.pf {k} ({lcell(v[0])}, {lnums(v[1])})'
    if f == 'pr':
        return f'.pr {k} ({lprun(v[0])}, {lnums(v[1])})'
    if f in ('sv', 'ad'):
        return f'.{f} {k} ({lcell(v[0])}, {lcell(v[1])})'
    if f in ('env', 'src'):
        return f'.{f} {k} {lcell(v)}'
    if f == 'eqs':
        return f'.eq ({lcell(k[0])}, {lcell(k[1])})'
    if f == 'dq':
        return f'.dq ({lcell(k[0])}, {lprun(k[1])})'
    if f == 'cd':
        return f'.cd ⟨{lcell(k[0])}, [{", ".join(map(larm, k[1]))}]⟩'
    raise ValueError(e)


def ltrie(rows):
    """The trie `getF` reads (`Check.getF`): key `0` at the root, key `m + 1` in the left child at `m / 2` for `m`
    even, in the right one otherwise."""
    if not rows:
        return '.nil'
    root = rows.get(0)
    left = {(k - 1) // 2: t for k, t in rows.items() if k > 0 and (k - 1) % 2 == 0}
    right = {(k - 1) // 2: t for k, t in rows.items() if k > 0 and (k - 1) % 2 == 1}
    return f'(.node {"(some " + root + ")" if root else "none"} {ltrie(left)} {ltrie(right)})'


def no_read(H, a):
    if a[0] == 'load':
        return tuple(a[1:]) not in H.reads
    if a[0] == 'hint':
        h = a[1]
        return not (h[0] == 'log2Ceil' and h[1][0] == 'heap')
    return True


def lcert(W, init, H):
    """The local certificate of one walk, as a Lean term, and its statistics."""
    def mark(x):
        if not x.need:
            x.need = True
            for y in x.srcs or ():
                mark(y)
    for rec in W.recs:
        if rec[0] != 'jm':
            for x in rec[2]:
                mark(x)
    for x in W.tail:
        mark(x)
    num = [0]
    rows = {}

    def take(rs):
        out = 0
        for x in rs:
            if x.need:
                x.num = num[0]
                rows[num[0]] = f'⟨{lent(x.ent, x.val)}, {x.lo}, {x.hi}, {x.b}⟩'
                num[0] += 1
                out += 1
        return out
    n0 = take(init)
    recs, skip = [], 0
    for rec in W.recs:
        if rec[0] == 'jm':
            take(rec[1][5])
            continue
        m = take(rec[3])
        cs = sorted(x.num for x in rec[2])
        s = rec[1]
        if rec[0] == 'st' and not cs and not m and s[0] == 'a' and no_read(H, s[1]):
            skip += 1
            continue
        if skip:
            recs.append(f'.skip {skip}')
            skip = 0
        if rec[0] == 'st':
            recs.append(f'.st {lnums(cs)} {m} {"true" if rec[5] else "false"}')
        else:
            js = [lnums([y.num for y in x.srcs]) for x in rec[5] if x.need] if len(rec) > 5 else []
            recs.append(f'.br {lnums(cs)} {m} {lnums(rec[4])} [{", ".join(js)}]')
    if skip:
        recs.append(f'.skip {skip}')
    tail = lnums(sorted(x.num for x in W.tail))
    text = f'⟨{ltrie(rows)}, {n0}, {W.exit}, [{", ".join(recs)}], {tail}⟩'
    return text, dict(rows=num[0], recs=len(recs))


SIGW = '(fun f ↦ bif f == core.name then hcert.sig else (csigs.lookup f).getD {})'


def module(pack, items, po, loops):
    """`Gen/<pack>/HeapL.lean`: each function's local certificates and the kernel's check of them."""
    imps = {'LeanVM.Guest.CoreMode.HeapL', f'LeanVM.Guest.CoreMode.Pows.«{pack}»'}
    out = []
    for k, texts in items:
        imps.add(f'LeanVM.Guest.Pack.«{po[k][0]}».{po[k][1]}')
        imps.add(f'LeanVM.Guest.CoreMode.Gen.«{po[k][0]}».{"DataLC" if k in loops else "DataC"}')
        defs = ''.join(f'noncomputable def lcert{i} : CoreMode.HL.LCert :=\n  data% {t}\n' for i, t in enumerate(texts))
        ls = ', '.join(f'lcert{i}' for i in range(len(texts)))
        out.append(f'namespace LeanVM.Guest.Fn.«{k}»\n\n@[expose] public section\n\n{defs}\n'
                   f'/-- `{k}`: the heap check by its rows. -/\n'
                   f'theorem heap_okL : CoreMode.heapOkL Fn.«{k}».pows {SIGW} core hcert [{ls}] = true := by\n'
                   f'  decide +kernel\n\nend\n\nend LeanVM.Guest.Fn.«{k}»\n')
    head = (f'/-\n  LeanVM.Guest.CoreMode.Gen.«{pack}».HeapL\n\n  Generated by `scripts/core-mode/heapl.py`; do not edit.\n'
            f'  The heap checks by rows of `{items[0][0]}` and {len(items) - 1} more.\n-/\n\nmodule\n\n' +
            ''.join(f'public import {m}\n' for m in sorted(imps)) +
            'public meta import LeanVM.Guest.DataLit\n\nset_option maxRecDepth 100000\nset_option linter.all false\n'
            'set_option Elab.async false\n\n')
    return head + '\n'.join(out)


def emit_pack(pack, only=None, path=None):
    """The module of one pack (the functions `only` of it, if given)."""
    import heap
    import loopcc
    po = heap.pack_of()
    R = results()
    loops = set(R[1])
    by = collections.defaultdict(list)
    for k, r, H, sigOf, params, body in functions():
        if po[k][0] != pack or (only and k not in only):
            continue
        W, init = run(k, H, sigOf, params, body)
        t, st = lcert(W, init, H)
        by[k].append(t)
        print(k, r, st)
    text = module(pack, sorted(by.items()), po, loops)
    with open(path or os.path.join(HERE, '..', '..', 'LeanVM', 'Guest', 'CoreMode', 'Gen', pack, 'HeapL.lean'), 'w') as f:
        f.write(text)


if __name__ == '__main__':
    only = None
    if '--fn' in sys.argv:
        only = set(sys.argv[sys.argv.index('--fn') + 1].split(','))
    if '--pack' in sys.argv:
        emit_pack(sys.argv[sys.argv.index('--pack') + 1], only,
                  sys.argv[sys.argv.index('--out') + 1] if '--out' in sys.argv else None)
    else:
        stats(only)

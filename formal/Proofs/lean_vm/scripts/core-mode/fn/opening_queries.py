"""`opening_queries`' contracts (`sigc.py`): its specializations `opening_queries__L{base}_L{folds}_L{leaf_cells}_L{path_depth}`
and their loops, the counts runtime (`n_iters_g`, `odd_g`), the level's queries up to `n_last`'s exponent, each opened."""
from sigseed import cell, num, ex, run, prun, lt, sig
import fnrules
QW, Q_WINS, Q_FOLD = fnrules.guest_const('QW'), fnrules.guest_const('Q_WINS'), fnrules.guest_const('Q_FOLD')
EQW_0 = fnrules.guest_const('EQW_0')
SPLIT_TAB, SPLIT_TAB_LEN = fnrules.guest_const('SPLIT_TAB'), fnrules.guest_const('SPLIT_TAB_LEN')


def win(path_depth):
    """Where a path's run keeps its position's windows, past its levels' nodes and siblings and the cap leaf's node."""
    return 4 * path_depth + 2


def n_win(path_depth):
    """A position's windows: its path's, then the cap leaf's index."""
    return path_depth // QW + 1


def reads(base, folds, path_depth, eqw, queries, tabs, n_last):
    """What a level's opened paths read, by frame cell: the weights at `eqw`, `EQW_0` at level 0 (`base = 1`) and
    the eq table's `2^folds` entries deeper, the positions and
    the windows' pointers of the queries up to `n_last`'s exponent, each pointer's windows, and the split table past
    `tabs`. Returns `pre`, `preR`, `preP`."""
    wins = run(cell(Q_WINS, [(queries, 1)]), num(0), ex(n_last, 1), 1, 0)
    return [cell(j, [(eqw, 1)]) for j in range(EQW_0 if base else 2 ** folds)], \
        [run(cell(0, [(queries, 1)]), num(0), ex(n_last, 1), 1, 0), wins,
         run(cell(SPLIT_TAB, [(tabs, 1)]), num(0), num(SPLIT_TAB_LEN), 1, 0)], \
        [prun(wins, range(n_win(path_depth)))]


# every query's fold, written at its return
_FOLDS = run(cell(Q_FOLD, [(5, 1)]), num(0), ex(9, 1), 1, 0)


# `opening_queries(cap, flags, eqw, queries, tabs, n_iters_g, odd_g, n_last, zeros)`: every query's fold written
def _main(base, folds, path_depth):
    pre, preR, preP = reads(base, folds, path_depth, 4, 5, 6, 9)
    return sig(range(11), None, [], pre=pre, preR=preR, preP=preP, postR=[_FOLDS])


# its loop (`xi, n_iters_g, links, queries, n_last, zeros, eqw, tabs, cap, flags`): the run of the path before the
# iteration's first read at `links·xi^paths`, `paths` the positions an iteration opens.
def _loop(base, folds, path_depth):
    pre, preR, preP = reads(base, folds, path_depth, 8, 5, 9, 6)
    return sig(range(12), 12, [], pre=pre + [cell(0, [(2, 2 if base else 1), (4, 1)])], preR=preR, preP=preP,
               term=[lt(ex(2), ex(3))])


CONTRACTS = {}
for _k, (_b, _f, _, _d) in fnrules.shapes('opening_queries').items():
    CONTRACTS[_k] = _main(_b, _f, _d)
    CONTRACTS[_k + '_loop0'] = _loop(_b, _f, _d)

# The folds are its semantic contract's (`CoreMode/Fn/opening_queries/`): each path writes its query's, and the paths'
# marks (`oqMark`), each a path's own, put every query among them, which no static signature says. So its heap signature
# does not give its contract's fold run (`CFun.xpost`, `sem.py`).
SEM_XPOST = {_k: [_FOLDS] for _k in fnrules.shapes('opening_queries')}


# ---- the reads of a path through the run of the path before it (`walk_link`), in `opening_first` and the loops

def walks(k, path_depth):
    """The paths `k`'s body ties to the run before: for each top-level `match` of `path_depth + 3` arms (the tie's),
    `(tie, prev, ws, own)`: its selector, the pointer its arms read the run before through, `ws[c] = (w, off)`, the
    word arm `1 <= c <= path_depth + 1` loads through it and its offset (the cap leaf's index window, `c = 1`; the
    parting window, `c >= 2`; arm `path_depth + 2`, the same position, loads only into cells the path wrote), and
    whether `prev` is a frame address of the body (level 0's second path, tied to the first's run:
    its loads through it are of frame cells, stores for the certificate, `FA_STORES`) or a word read back from the
    links."""
    key = (k, path_depth)
    if key not in _WALKS:
        I = fnrules.I
        body = I.CORE[I.callee(k)][1]
        own = {s[1][1] for s in I.stmts(body) if s[0] == 'a' and s[1][0] == 'frameAddr'}
        index = win(path_depth) + n_win(path_depth) - 1
        out = []
        for s in body:
            if s[0] != 'match' or len(s[2]) != path_depth + 3:
                continue
            a = next((x[1] for x in s[2][1] if x[0] == 'a' and x[1][0] == 'load' and x[1][3] == index and
                      x[1][2] not in own), None) or \
                next((x[1] for x in s[2][2] if x[0] == 'a' and x[1][0] == 'load' and x[1][3] == index and
                     x[1][2] in own), None)
            if a is None:
                continue
            prev, ws = a[2], {1: (a[1], index)}
            for c in range(2, path_depth + 2):
                off = win(path_depth) + (c - 2) // QW
                ws[c] = next((x[1][1], off) for x in s[2][c] if x[0] == 'a' and x[1][0] == 'load' and x[1][2] == prev
                             and x[1][3] == off)
            out.append((s[1], prev, ws, prev in own))
        _WALKS[key] = out
    return _WALKS[key]


_WALKS = {}


def _linked(k, path_depth):
    """`walks`' paths whose `prev` is read back from the links, as `(tie, prev, ws)`."""
    return [w[:3] for w in walks(k, path_depth) if not w[3]]


def path_depth_of(k):
    """The path depth of a function that walks paths: `opening_queries`' loops, and `opening_first`, which registers
    its own (`fn/opening_first.py`); the hooks below answer for both."""
    return _DEPTHS.get(fnrules.I.callee(k))


def xpre(k):
    """`SEM_XPRE`'s entry of an opening function: its ghosts, each such path's `prev` then its `tie`, and for each
    window's offset the run of the one cell `[prev]·g^off`, there where the tie's exponent is not `0` (stride `0`, up
    to the tie's exponent): the cells of the run of the path before, which its semantic precondition gives
    (`CoreMode/Fn/opening_queries/`), not written before the level's first path, whose `prev` is `0`."""
    d = path_depth_of(k)
    vs, runs = [], []
    for j, (tie, prev, _) in enumerate(_linked(k, d)):
        vs += [prev, tie]
        runs += [((((('g', 2 * j), 1),), off), 0, ((), 0), (((('g', 2 * j + 1), 1),), 0))
                 for off in range(win(d), win(d) + n_win(d))]
    # as its Lean data lists them (`CoreMode.FnReg.vgLoops`)
    src = fnrules.src(k)
    data = dict((f, tuple(v)) for f, v in fnrules.lean_def(src, 'Data', 'vgLoops'))
    if data.get(fnrules.I.callee(k)) != tuple(vs):
        raise SystemExit('fn/opening_queries.py: the ghost values of %s are %s, CoreMode/Fn/%s/Data.lean `vgLoops` '
                         'says %s' % (k, vs, src, data.get(fnrules.I.callee(k))))
    return tuple(vs), runs


def _sub(k, c):
    d = path_depth_of(k)
    if d is None:
        return None
    GB = fnrules.I.GB
    for j, (tie, prev, ws) in enumerate(_linked(k, d)):
        if c[0] == ((prev, 1),) and any(off == c[1] for _, off in ws.values()):
            return ('sub', c, ((((GB + 2 * j, 1),), c[1]), 0, ('num', 0), ('val', GB + 2 * j + 1)))
    return None


def sub(k, c):
    """A read through `prev`: a cell of its ghost's run of that offset, stated under the site's path (the tie's arm)."""
    r = _sub(k, c)
    return r and ('under', None, r)


def _arm(k, g, lo):
    """The path of `k` and the arm `c >= lo` of its tie among the branch conditions `g`, or None."""
    d = path_depth_of(k)
    for tie, prev, ws, _ in walks(k, d) if d is not None else ():
        for c in g:
            if c[0] == 'arm' and c[1] == tie and lo <= c[2] < d + 2:
                return prev, ws, c[2]
    return None


def ghost(k, r):
    """`CoreMode.vgSub`: under an arm `c >= 1` of the tie, the read through `prev` in its ghost's run."""
    return r[0] == 'under' and r[2][0] == 'sub' and _arm(k, r[1], 1) is not None and _sub(k, r[2][1]) == r[2]


# a path window's patterns: `[g^n] = n`, `n < 2^QW`
_WIN = 2 ** QW


def fam(k, r):
    """Its own family (`CoreMode.Own.opening_queries.fams`): under an arm `c >= 2` of a tie, the window `w` that arm
    reads through `prev` (the path before's, at the level they part) is a path window's: `e(w·g^j) < n`,
    `2^QW + j <= n`; in a branch of a level-0 specialization's parity test, `odd_g`'s exponent (`_odd_bound`)."""
    if r[0] != 'under':
        return False
    m = _odd_bound(k, r[1])
    if m is not None:
        # a level-0 specialization's parity: `e(odd_g) < n`, and a cell `[B]·[odd_g]·g^o` one of `[B]·g^(o + t)`, `t < n`
        odd, x = _odd(k)[0], r[2]
        if x[0] == 'lt':
            return x[1] == ('val', odd) and x[2][0] == 'num' and m <= x[2][1] < 2 ** 62
        if x[0] == 'subP' and len(x[1][0]) == 2 and all(e == 1 for _, e in x[1][0]) and odd in dict(x[1][0]):
            B = next(v for v, _ in x[1][0] if v != odd)
            return m <= len(x[2]) and all((((B, 1),), x[1][1] + j) in x[2] for j in range(m))
        return False
    if r[2][0] != 'lt' or r[2][2][0] != 'num':
        return False
    p = _arm(k, r[1], 2)
    if p is None:
        return False
    w, x = p[1][p[2]][0], r[2][1]
    m = (((w, 1),), 0) if x == ('val', w) else x[1] if x[0] == 'mono' else None
    return m is not None and m[0] == ((w, 1),) and _WIN + m[1] <= r[2][2][1] < 2 ** 62


def _odd(k):
    """A level-0 specialization's parity test, `(odd, c)`: its parameter `odd_g` and the guard `c = odd_g + 1` of its
    top-level `ite`, whose zero branch has `odd_g = 1` and whose other branch asserts `odd_g = g`; else None."""
    if k not in _ODD:
        I = fnrules.I
        _ODD[k] = None
        if k in CONTRACTS and not k.endswith('_loop0') and fnrules.shapes('opening_queries')[k][0] == 1:
            odd, body = fnrules.param('opening_queries', 'odd_g'), I.CORE[k][1]
            cs = {s[1][1]: I.POWS.get(s[1][2][0]) for s in body if s[0] == 'a' and s[1][0] == 'const' and s[1][2][1] == 0}
            for s in body:
                if s[0] != 'ite':
                    continue
                g = next((x[1] for x in body if x[0] == 'a' and x[1][0] == 'add' and x[1][1] == s[1] and
                          sorted(x[1][2:], key=lambda v: v != odd)[0] == odd and
                          cs.get(sorted(x[1][2:], key=lambda v: v != odd)[1]) == 0), None)
                ncs = {x[1][1]: I.POWS.get(x[1][2][0]) for x in s[3] if x[0] == 'a' and x[1][0] == 'const'}
                if g is not None and not s[2] and any(x[0] == 'a' and x[1][0] == 'assertEq' and x[1][1] == odd and
                                                      ncs.get(x[1][2]) == 1 for x in s[3]):
                    _ODD[k] = (odd, s[1])
    return _ODD[k]


_ODD = {}


def _odd_bound(k, g):
    """`e(odd_g)`, plus one, on a path of the branch conditions `g`: `1` in the zero branch of its parity test, `2`
    in the other; None elsewhere."""
    p = _odd(k)
    if p is None:
        return None
    return 1 if ('zero', p[1]) in g else 2 if ('nonzero', p[1]) in g else None


def fact(EM, base):
    """The solver's facts of the functions' own family (`fam`), each stated under the site's path: `e(w·g^j) < n` of
    a window `w` read through `prev`; `e(odd_g) < n` in a branch of a level-0 specialization's parity test."""
    def f(self, st, a, b):
        g = tuple(dict.fromkeys(self.X.path))
        m = _odd_bound(self.k, g)
        if m is not None and not b[0] and m <= b[1] < 2 ** 62 and a == (((_odd(self.k)[0], 1),), 0):
            x = ('val', _odd(self.k)[0])
            return [self.use(('odd', b[1], g), ('under', g, ('lt', x, ('num', b[1]))))]
        if path_depth_of(self.k) is None or b[0] or not b[1] < 2 ** 62 or len(a[0]) != 1 or a[0][0][1] != 1:
            return None
        p = _arm(self.k, g, 2)
        w = a[0][0][0]
        if p is None or p[1][p[2]][0] != w or not _WIN + a[1] <= b[1] or EM.C.idxF(st.env, ('val', w)) != (((w, 1),), 0):
            return None
        x = ('val', w) if a[1] == 0 else ('mono', (((w, 1),), a[1]))
        return [self.use(('win', w, a[1], b[1], g), ('under', g, ('lt', x, ('num', b[1]))))]
    return f


_DEPTHS = {}
for _k, (_b, _f, _, _d) in fnrules.shapes('opening_queries').items():
    _DEPTHS[_k] = _DEPTHS[_k + '_loop0'] = _d
SEM_XPRE = {_k + '_loop0': (lambda _k=_k: xpre(_k + '_loop0')) for _k in fnrules.shapes('opening_queries')}
# its loads through its own runs' addresses, of cells its frame has written, are stores (`infer.FA_STORES`)
FA_STORES = {_k + '_loop0' for _k in fnrules.shapes('opening_queries')}
# a level-0 specialization's first link, `links·odd_g`, among the links written (`lastres`), in each branch of its
# parity test (`dup`)
FEATURES = {_k: [{'dup', 'lastres'}] for _k, _s in fnrules.shapes('opening_queries').items() if _s[0] == 1}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []


# its exponent facts (`Res.expFacts`, `ExpOk`): its runtime count's and the level's last query's exponents, carried
# down from its callers (its `expCarry`, `CoreMode.carryExpB`)
EXP_FACTS = fnrules.lean_def('opening_queries', 'Data', 'expFacts')


def arg_bound_mono(k, x):
    """Its exponent bound of the parameter `x` (`EXP_FACTS`): where the parameter times a power of `g` bounds a
    callee's run."""
    return next((b for f, p, o, b in EXP_FACTS if f == k and p == x and o is None), None)

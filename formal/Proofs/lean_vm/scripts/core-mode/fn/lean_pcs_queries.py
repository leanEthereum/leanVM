"""`lean_pcs_queries`' contracts (`sigc.py`): its specializations `lean_pcs_queries__L{base}_L{w}` and their loops, a level's `n_g`
queries each hashed up its path of `w` windows, the path of iteration `g^i` tied to record `i` of `links` and written to
record `i + 1`."""
from sigseed import cell, num, ex, run, lt, sig
import fnrules

_P = fnrules.rule('lean_pcs_path')
QW, LEAN_PCS_REC = _P.QW, _P.LEAN_PCS_REC
REC_WINS, REC_FOLD, REC_LEAF, REC_REST = _P.REC_WINS, _P.REC_FOLD, _P.REC_LEAF, _P.REC_REST
SPLIT_TAB, SPLIT_TAB_LEN = _P.SPLIT_TAB, _P.SPLIT_TAB_LEN
Q_WINS, Q_FOLD = fnrules.guest_const('Q_WINS'), fnrules.guest_const('Q_FOLD')
EQW_0, LEAN_PCS_ROW = fnrules.guest_const('EQW_0'), fnrules.guest_const('LEAN_PCS_ROW')


def reads(base, eqw, queries, tabs, hi):
    """What a level's queries read, but for the cells behind a pointer: level 0's weights or the eq table's entries at
    `eqw`, the windows' pointers of the queries below `hi`, and the split tables past `tabs`. Each pointer's windows and
    cap leaf's index are the semantic preconditions' (`CoreMode/Fam/LeanPcsRecDefs.lean`'s `QWin`): no static pointer fact
    is stated over a run of run-time bound."""
    wins = run(cell(Q_WINS, [(queries, 1)]), num(0), hi, 1, 0)
    split = run(cell(SPLIT_TAB, [(tabs, 1)]), num(0), num(2 * SPLIT_TAB_LEN), 1, 0)
    return [cell(j, [(eqw, 1)]) for j in range(EQW_0 if base else LEAN_PCS_ROW)], [wins, split]


# every query's fold, written at its return
_FOLDS = run(cell(Q_FOLD, [(5, 1)]), num(0), ex(7), 1, 0)


# `lean_pcs_queries(cap, flags, eqw, queries, tabs, n_g)`, returning `0`
def _main(base):
    pre, preR = reads(base, 4, 5, 6, ex(7))
    return sig(range(8), None, [8], pre=pre, preR=preR, postR=[_FOLDS])


# its loop (`xi, n_g, links, queries, n_last, eqw, tabs, cap, flags`): records `1 .. e(xi)` written by the iterations
# before, record `0`'s windows' pointer by the caller. The cells behind a record's windows and leaf pointers are its
# semantic precondition's (`RecPtr`).
def _loop(base):
    pre, preR = reads(base, 7, 5, 8, ex(6, 1))
    rec = lambda k: _P.records(4, 2, k)
    preR += [rec(k) for k in (REC_WINS, REC_FOLD, REC_LEAF, REC_REST)]
    return sig(range(11), 11, [], pre=pre + [cell(REC_WINS, [(4, 1)])], preR=preR, term=[lt(ex(2), ex(3))])


CONTRACTS = {}
for _k, (_b, _) in fnrules.shapes('lean_pcs_queries').items():
    CONTRACTS[_k] = _main(_b)
    CONTRACTS[_k + '_loop0'] = _loop(_b)

# The folds are its semantic contract's (`CoreMode/Fn/lean_pcs_queries/`): each leaf writes its query's, and the paths'
# marks, each a path's own, put every query among them.
SEM_XPOST = {_k: [_FOLDS] for _k in fnrules.shapes('lean_pcs_queries')}

# ---- a tie other than the first's has a path before

_DISPATCH = {}


def dispatch(k):
    """A loop's `(xi, met)`, its counter and its path's tie, the dispatch's selector; else None."""
    name = fnrules.I.callee(k)
    if name not in _DISPATCH:
        _DISPATCH[name] = None
        if name.endswith('_loop0') and name[:-6] in fnrules.shapes('lean_pcs_queries'):
            params, body = fnrules.I.CORE[name][:2]
            mets = {s[1] for s in body if s[0] == 'dispatch'}
            if len(mets) == 1 and params:
                _DISPATCH[name] = params[0], mets.pop()
    return _DISPATCH[name]


def _tied(k, g):
    """A dispatch arm of a tie other than the first's among the branch conditions `g`."""
    d = dispatch(k)
    return d is not None and any(c[0] == 'arm' and c[1] == d[1] and c[2] > 0 for c in g)


_COUNTS = {}


def counts(k):
    """A function's `(n_g, n_last)`, the level's queries and that number less one, by value: the loop's parameters; in
    `lean_pcs_queries` its parameter and the product with `g^-1`. Else None."""
    name = fnrules.I.callee(k)
    if name not in _COUNTS:
        _COUNTS[name] = None
        base = name[:-6] if name.endswith('_loop0') else name
        if base in fnrules.shapes('lean_pcs_queries'):
            params, body = fnrules.I.CORE[name][:2]
            if name != base:
                _COUNTS[name] = params[1], params[4]
            else:
                # the loop's fifth argument, `n_last`
                lasts = {s[3][4] for s in body if s[0] == 'callIf' and len(s[3]) > 4}
                if len(lasts) == 1:
                    _COUNTS[name] = params[5], lasts.pop()
    return _COUNTS[name]


def _relations(k):
    """`e(n_last) < e(n_g)` and `e(n_g) < e(n_last) + 2`: together `e(n_last) + 1 = e(n_g)`."""
    c = counts(k)
    if c is None:
        return ()
    n_g, n_last = c
    return ('lt', ('val', n_last), ('val', n_g)), ('lt', ('val', n_g), ('mono', (((n_last, 1),), 2)))


# a level's queries are fewer than this (`n_g = g^n`, `1 <= n < Q_CAP`, at every honest instance)
Q_CAP = fnrules.lean_def('lean_pcs_queries', 'FamDefs', 'countCap')


def arg_bound_mono(k, x):
    """The exponent bound of the argument `n_last`, the level's count less one, which bounds its loop's runs: its family
    proves the residual."""
    c = counts(k)
    return Q_CAP if c is not None and x == c[1] else None


def _capped(k, r):
    """`e(n_last) < n`, `Q_CAP - 1 <= n`."""
    c = counts(k)
    return c is not None and r[0] == 'lt' and r[1] == ('val', c[1]) and r[2][0] == 'num' and Q_CAP - 1 <= r[2][1] < 2 ** 62


# the loop's exponent facts (`Res.expFacts`, `ExpOk`): its `n_last` below the cap, as its Lean data lists them
EXP_FACTS = fnrules.lean_def('lean_pcs_queries', 'Data', 'expFacts')


def _below(k, r):
    """In `lean_pcs_queries`, `e(n_last·g) < e(n_g·g)`, `n_last` as the product `n_g·c` with the constant `c = g^-1`: the
    loop's run of queries lies within the function's."""
    c = counts(k)
    if c is None or fnrules.I.callee(k).endswith('_loop0'):
        return False
    n_g = c[0]
    cs = [s[1][3] for s in fnrules.I.CORE[fnrules.I.callee(k)][1]
          if s[0] == 'a' and s[1][0] == 'mul' and s[1][1] == c[1]]
    return len(cs) == 1 and r == ('lt', ('mono', (((n_g, 1), (cs[0], 1)), 1)), ('mono', (((n_g, 1),), 1)))


def fam(k, r):
    """Its own family (`CoreMode.Own.lean_pcs_queries.fams`): under a dispatch arm `c > 0` of the tie, `0 < e(xi)`; anywhere,
    the count of the level's queries and the count less one."""
    if r[0] == 'under' and _tied(k, r[1]) and r[2] == ('lt', ('num', 0), ('val', dispatch(k)[0])):
        return True
    q = r[2] if r[0] == 'under' else r
    return q in _relations(k) or _capped(k, q) or _below(k, q)


def fact(EM, base):
    """The solver's facts of the family (`fam`)."""
    def f(self, st, a, b):
        d = dispatch(self.k)
        g = tuple(dict.fromkeys(self.X.path))
        c = counts(self.k)
        if c is not None:
            n_g, n_last = c
            for r, sides in zip(_relations(self.k), (((((n_last, 1),), 0), (((n_g, 1),), 0)),
                                                     ((((n_g, 1),), 0), (((n_last, 1),), 2)))):
                if (a, b) == sides:
                    return [self.use(('counts', r, g), ('under', g, r) if g else r)]
        if d is None or not _tied(self.k, g) or a != ((), 0) or b != (((d[0], 1),), 0):
            return None
        return [self.use(('tied', g), ('under', g, ('lt', ('num', 0), ('val', d[0]))))]
    return f


# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

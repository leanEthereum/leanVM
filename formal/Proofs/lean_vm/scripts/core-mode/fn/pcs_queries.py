"""`pcs_queries`' contracts (`sigc.py`): its specializations `pcs_queries__L{base}_L{w}` and their loops, a level's `n_g`
queries each hashed up its path of `w` windows, the path of iteration `g^i` tied to record `i` of `links` and written to
record `i + 1`."""
from sigseed import cell, num, ex, run, prun, lt, sig
import fnrules

_P = fnrules.rule('pcs_path')
QW, PCS_REC = _P.QW, _P.PCS_REC
REC_WINS, REC_FOLD, REC_LEAF, REC_REST = _P.REC_WINS, _P.REC_FOLD, _P.REC_LEAF, _P.REC_REST
SPLIT_TAB, SPLIT_TAB_LEN = _P.SPLIT_TAB, _P.SPLIT_TAB_LEN
Q_WINS, Q_FOLD = fnrules.guest_const('Q_WINS'), fnrules.guest_const('Q_FOLD')
LANES_0, PCS_ROW = fnrules.guest_const('LANES_0'), fnrules.guest_const('PCS_ROW')


def reads(base, w, eqw, queries, tabs, hi):
    """What a level's queries read: the eq table's entries at `eqw`, the windows' pointers of the queries below `hi`,
    each pointer's windows and cap leaf's index, and the split tables past `tabs`."""
    wins = run(cell(Q_WINS, [(queries, 1)]), num(0), hi, 1, 0)
    split = run(cell(SPLIT_TAB, [(tabs, 1)]), num(0), num(2 * SPLIT_TAB_LEN), 1, 0)
    return ([cell(j, [(eqw, 1)]) for j in range(LANES_0 if base else PCS_ROW)], [wins, split],
            [prun(wins, range(w + 1))])


# every query's fold, written at its return
_FOLDS = run(cell(Q_FOLD, [(5, 1)]), num(0), ex(7), 1, 0)


# `pcs_queries(cap, flags, eqw, queries, tabs, n_g)`, returning `0`
def _main(base, w):
    pre, preR, preP = reads(base, w, 4, 5, 6, ex(7))
    return sig(range(8), None, [8], pre=pre, preR=preR, preP=preP, postR=[_FOLDS])


# its loop (`xi, n_g, links, queries, n_last, eqw, tabs, cap, flags`): records `1 .. e(xi)` written by the iterations
# before, record `0`'s windows' pointer by the caller.
def _loop(base, w):
    pre, preR, preP = reads(base, w, 7, 5, 8, ex(6, 1))
    rec = lambda k: _P.records(4, 2, k)
    preR += [rec(k) for k in (REC_WINS, REC_FOLD, REC_LEAF, REC_REST)]
    preP += [prun(rec(REC_WINS), range(w + 1)), prun(rec(REC_LEAF), range(3))]
    return sig(range(11), 11, [], pre=pre + [cell(REC_WINS, [(4, 1)])], preR=preR, preP=preP,
               term=[lt(ex(2), ex(3))])


CONTRACTS = {}
for _k, (_b, _w) in fnrules.shapes('pcs_queries').items():
    CONTRACTS[_k] = _main(_b, _w)
    CONTRACTS[_k + '_loop0'] = _loop(_b, _w)

# The folds are its semantic contract's (`CoreMode/Fn/pcs_queries/`): each leaf writes its query's, and the paths'
# marks, each a path's own, put every query among them.
SEM_XPOST = {_k: [_FOLDS] for _k in fnrules.shapes('pcs_queries')}

# ---- a tie other than the first's has a path before

_DISPATCH = {}


def dispatch(k):
    """A loop's `(xi, met)`, its counter and its path's tie, the dispatch's selector; else None."""
    name = fnrules.I.callee(k)
    if name not in _DISPATCH:
        _DISPATCH[name] = None
        if name.endswith('_loop0') and name[:-6] in fnrules.shapes('pcs_queries'):
            params, body = fnrules.I.CORE[name][:2]
            mets = {s[1] for s in body if s[0] == 'dispatch'}
            if len(mets) == 1 and params:
                _DISPATCH[name] = params[0], mets.pop()
    return _DISPATCH[name]


def _tied(k, g):
    """A dispatch arm of a tie other than the first's among the branch conditions `g`."""
    d = dispatch(k)
    return d is not None and any(c[0] == 'arm' and c[1] == d[1] and c[2] > 0 for c in g)


def fam(k, r):
    """Its own family (`CoreMode.Own.pcs_queries.fams`): under a dispatch arm `c > 0` of the tie, `0 < e(xi)`."""
    return r[0] == 'under' and _tied(k, r[1]) and r[2] == ('lt', ('num', 0), ('val', dispatch(k)[0]))


def fact(EM, base):
    """The solver's facts of the family (`fam`)."""
    def f(self, st, a, b):
        d = dispatch(self.k)
        g = tuple(dict.fromkeys(self.X.path))
        if d is None or not _tied(self.k, g) or a != ((), 0) or b != (((d[0], 1),), 0):
            return None
        return [self.use(('tied', g), ('under', g, ('lt', ('num', 0), ('val', d[0]))))]
    return f


# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

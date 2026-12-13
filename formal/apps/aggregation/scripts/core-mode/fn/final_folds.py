"""`final_folds`' contracts (`sigc.py`): its specializations `final_folds__L{mu}_L{n_hs}_L{hs_bits}` and their loops,
the query count runtime (`n_g`, cell 4)."""
from sigseed import cell, num, ex, run, lt, sig
import fnrules
Q_FOLD = fnrules.guest_const('Q_FOLD')


def _queries(o, lo, hi):
    """The queries' positions and folds read at frame cell `o`, from `lo` to `hi`."""
    return [run(cell(k, [(o, 1)]), lo, hi, 1, 0) for k in (0, Q_FOLD)]


# `final_folds(queries, hs, n_g)`: the final polynomial's coefficients `hs·g^j`, `j < n_hs`, and every query's
# position and fold read.
def _main(n_hs):
    return sig(range(5), None, [], pre=[cell(j, [(3, 1)]) for j in range(n_hs)], preR=_queries(2, num(0), ex(4)))


# its loop (`xq, n_g, queries, hs`): the query `queries·xq` read.
def _loop(n_hs):
    return sig(range(6), 6, [], pre=[cell(j, [(5, 1)]) for j in range(n_hs)], preR=_queries(4, ex(2), ex(3)),
               term=[lt(ex(2), ex(3))])


CONTRACTS = {}
for _k, (_, _h, _) in fnrules.shapes('final_folds').items():
    CONTRACTS[_k] = _main(_h)
    CONTRACTS[_k + '_loop0'] = _loop(_h)

# its own Lean files beside its Functions proofs' `Functions/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

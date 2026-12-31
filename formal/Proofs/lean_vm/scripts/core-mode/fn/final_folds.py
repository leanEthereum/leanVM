"""`final_folds`' contracts (`sigc.py`): its specializations `final_folds__L{mu}` and their loops, the query count
runtime (`n_g`, cell 5)."""
from sigseed import cell, num, ex, run, lt, sig
import fnrules
Q_FOLD = fnrules.guest_const('Q_FOLD')


def _queries(o, lo, hi):
    """The queries' positions and folds read at frame cell `o`, from `lo` to `hi`."""
    return [run(cell(k, [(o, 1)]), lo, hi, 1, 0) for k in (0, Q_FOLD)]


# `final_folds(queries, hs, n_g)`: the final polynomial's coefficients `hs·g^j`, `j < n_hs = 2^mu`, and every query's
# position and fold read.
def _main(n_hs):
    return sig(3, 0, pre=[cell(j, [(4, 1)]) for j in range(n_hs)], preR=_queries(3, num(0), ex(5)))


# its loop (`xq, n_g, queries, hs`): the query `queries·xq` read.
def _loop(n_hs):
    return sig(4, 0, pre=[cell(j, [(6, 1)]) for j in range(n_hs)], preR=_queries(5, ex(3), ex(4)),
               term=[lt(ex(3), ex(4))])


CONTRACTS = {}
for _k, (_mu,) in fnrules.shapes('final_folds').items():
    CONTRACTS[_k] = _main(2 ** _mu)
    CONTRACTS[_k + '_loop0'] = _loop(2 ** _mu)

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

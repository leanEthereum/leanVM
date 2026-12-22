"""`pcs_tree`'s contracts (`sigc.py`), one per level kind: its specializations `pcs_tree__L{base}_L{folds}`."""
import fnrules
from sigseed import cell, num, ex, run, prun, sig

_Q = fnrules.rule('pcs_queries')
PCS_WINDOWS = fnrules.guest_const('PCS_WINDOWS')


def _tree(folds):
    """`pcs_tree(queries, alphas, tabs, n_g, capsel, wsel)`: the `folds` fold challenges read at `alphas`; of the
    query records and the tables, what its arm of `pcs_queries` reads at the most windows; every query's fold written
    at return, as `pcs_queries` leaves it. The eq table, the cap and its flags are buffers of its own or of
    `pcs_cap_hints`. It returns the root's three cells."""
    _, preR, preP = _Q.reads(0, PCS_WINDOWS, 0, 2, 4, ex(5))
    return sig(range(8), None, [8, 9, 10], pre=[cell(j, [(3, 1)]) for j in range(folds)], preR=preR, preP=preP,
               postR=[run(cell(_Q.Q_FOLD, [(2, 1)]), num(0), ex(5), 1, 0)])


CONTRACTS = {k: _tree(folds) for k, (_, folds) in fnrules.shapes('pcs_tree').items()}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

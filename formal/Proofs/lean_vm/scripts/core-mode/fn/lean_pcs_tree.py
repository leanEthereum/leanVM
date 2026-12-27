"""`lean_pcs_tree`'s contracts (`sigc.py`), one per level kind: its specializations `lean_pcs_tree__L{base}_L{folds}`."""
import fnrules
from sigseed import cell, num, ex, run, sig

_Q = fnrules.rule('lean_pcs_queries')


def _tree(folds):
    """`lean_pcs_tree(queries, alphas, tabs, n_g, capsel, wsel)`: the `folds` fold challenges read at `alphas`; of the
    query records and the tables, what `lean_pcs_queries` reads but for the cells behind the windows' pointers, which are
    its semantic precondition's (`CoreMode/Fam/LeanPcsRecDefs.lean`'s `leanPcsTreeSem`); every query's fold written at
    return, as `lean_pcs_queries` leaves it. The eq table, the cap and its flags are buffers of its own or of
    `lean_pcs_cap_hints`. It returns the root's three cells."""
    _, preR = _Q.reads(0, 0, 2, 4, ex(5))
    return sig(range(8), None, [8, 9, 10], pre=[cell(j, [(3, 1)]) for j in range(folds)], preR=preR,
               postR=[run(cell(_Q.Q_FOLD, [(2, 1)]), num(0), ex(5), 1, 0)])


CONTRACTS = {k: _tree(folds) for k, (_, folds) in fnrules.shapes('lean_pcs_tree').items()}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

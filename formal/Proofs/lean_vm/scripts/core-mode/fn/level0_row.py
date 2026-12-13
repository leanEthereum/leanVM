"""`level0_row`'s contracts (`sigc.py`): its specializations `level0_row__L{folds}_L{z}`."""
import fnrules
from sigseed import cell, sig
Q_FOLD = fnrules.guest_const('Q_FOLD')

# `level0_row(eqw, query)`: the eq table's entries of the `2^folds - z` committed lanes read at `eqw`, the fold
# written in the query's record, the leaf digest's two cells in frame cells `4, 5`.
CONTRACTS = {k: sig(range(4), None, [4, 5], pre=[cell(j, [(2, 1)]) for j in range(2 ** folds - z)],
                    post=[cell(Q_FOLD, [(3, 1)])])
             for k, (folds, z) in fnrules.shapes('level0_row').items()}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

"""`level0_rows`' contracts (`sigc.py`): its specializations `level0_rows__L{folds}_L{z}`."""
import fnrules
from sigseed import cell, sig
Q_FOLD = fnrules.guest_const('Q_FOLD')

# `level0_rows(coefs, query0, query1)`: the rounds' challenges read at `coefs` and each query's position, its fold
# written in its record, each row's leaf digest's two cells in frame cells `5 .. 8`.
CONTRACTS = {k: sig(range(5), None, range(5, 9),
                    pre=[cell(j, [(2, 1)]) for j in range(2 * folds)] + [cell(0, [(q, 1)]) for q in (3, 4)],
                    post=[cell(Q_FOLD, [(q, 1)]) for q in (3, 4)])
             for k, (folds, _) in fnrules.shapes('level0_rows').items()}

# its own Lean files beside its Functions proofs' `Functions/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

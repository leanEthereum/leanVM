"""`level0_rows`' contracts (`sigc.py`): its specializations `level0_rows__L{folds}_L{z}`."""
import fnrules
from sigseed import cell, sig
EQW_0, Q_FOLD = fnrules.guest_const('EQW_0'), fnrules.guest_const('Q_FOLD')

# `level0_rows(eqw, query0, query1)`: the level's `EQW_0` weights read at `eqw`,
# each row's fold written in its query's record, each row's leaf digest's two cells in frame cells `5 .. 8`.
CONTRACTS = {k: sig(range(5), None, range(5, 9), pre=[cell(j, [(2, 1)]) for j in range(EQW_0)],
                    post=[cell(Q_FOLD, [(q, 1)]) for q in (3, 4)])
             for k in fnrules.shapes('level0_rows')}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

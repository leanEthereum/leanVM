"""`pcs_leaf0`'s contract (`sigc.py`)."""
import fnrules
from sigseed import cell, sig

Q_FOLD, LANES_0 = (fnrules.guest_const(c) for c in ('Q_FOLD', 'LANES_0'))

# `pcs_leaf0(eqw, query)`: the eq table's `LANES_0` entries read at `eqw`, the row's fold written in the query's
# record, the leaf node's address returned in frame cell `4`, the node's three cells behind it.
CONTRACTS = {'pcs_leaf0': sig(range(4), None, [4], pre=[cell(j, [(2, 1)]) for j in range(LANES_0)],
                              post=[cell(Q_FOLD, [(3, 1)])] + [cell(j, [(4, 1)]) for j in range(3)])}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

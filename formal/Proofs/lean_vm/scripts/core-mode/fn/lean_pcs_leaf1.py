"""`lean_pcs_leaf1`'s contract (`sigc.py`)."""
import fnrules
from sigseed import cell, sig

Q_FOLD, LEAN_PCS_FOLD = (fnrules.guest_const(c) for c in ('Q_FOLD', 'LEAN_PCS_FOLD'))

# `lean_pcs_leaf1(eqw, query)`: the eq table's `2^LEAN_PCS_FOLD` entries read at `eqw`, the row's fold written in the query's
# record, the leaf node's address returned in frame cell `4`, the node's three cells behind it.
CONTRACTS = {'lean_pcs_leaf1': sig(range(4), None, [4], pre=[cell(j, [(2, 1)]) for j in range(2 ** LEAN_PCS_FOLD)],
                              post=[cell(Q_FOLD, [(3, 1)])] + [cell(j, [(4, 1)]) for j in range(3)])}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

"""`lean_pcs_lane`'s contract (`sigc.py`)."""
import fnrules
from sigseed import cell, num, run, sig

# `lean_pcs_lane(tabs, x)`: reads `tabs[g^v]` for each byte `v` (`byte_value`); returns the lane rebuilt from `x`'s bytes,
# which is `x`, and its four pieces.
CONTRACTS = {'lean_pcs_lane': sig(range(4), None, [4, 5, 6, 7, 8],
                             preR=[run(cell(0, [(2, 1)]), num(0), num(fnrules.guest_const('BYTE_VALUES')), 1, 0)],
                             retV=['(4, %s)' % cell(0, [(3, 1)])])}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

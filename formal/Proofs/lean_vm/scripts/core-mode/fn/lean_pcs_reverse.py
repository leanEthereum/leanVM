"""`lean_pcs_reverse`'s contract (`sigc.py`)."""
import fnrules
from sigseed import cell, num, run, sig

# `lean_pcs_reverse(tabs, x)`: reads `tabs[g^v]` for each byte `v` (`byte_value`); returns `x` with its bytes reversed.
CONTRACTS = {'lean_pcs_reverse': sig(range(4), None, [4],
                                preR=[run(cell(0, [(2, 1)]), num(0), num(fnrules.guest_const('BYTE_VALUES')), 1, 0)])}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

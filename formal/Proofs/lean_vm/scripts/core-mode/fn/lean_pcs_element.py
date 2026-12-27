"""`lean_pcs_element`'s contract (`sigc.py`)."""
import fnrules
from sigseed import cell, num, run, sig

# `lean_pcs_element(tabs, x)`: reads `tabs[g^v]` for each byte `v` (`byte_value`); returns the four pieces of `x`'s bytes.
CONTRACTS = {'lean_pcs_element': sig(range(4), None, [4, 5, 6, 7],
                                preR=[run(cell(0, [(2, 1)]), num(0), num(fnrules.guest_const('BYTE_VALUES')), 1, 0)])}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

"""`lean_pcs_odd_value`'s contract (`sigc.py`)."""
import fnrules
from sigseed import cell, num, run, sig

# `lean_pcs_odd_value(tabs, el_value, carry, at)`: the byte table read at `tabs` (`lean_pcs_element`) and the carry `carry[0]`;
# the hinted value written at `el_value[0]` and the claim's last three cells at `at[0..3]`.
CONTRACTS = {'lean_pcs_odd_value': sig(range(6), None, [], pre=[cell(0, [(4, 1)])],
                                  preR=[run(cell(0, [(2, 1)]), num(0), num(fnrules.guest_const('BYTE_VALUES')), 1, 0)],
                                  post=[cell(0, [(3, 1)]), cell(0, [(5, 1)]), cell(1, [(5, 1)]), cell(2, [(5, 1)])])}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

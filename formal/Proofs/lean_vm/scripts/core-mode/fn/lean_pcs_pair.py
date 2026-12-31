"""`lean_pcs_pair`'s contract (`sigc.py`)."""
import fnrules
from sigseed import cell, num, run, sig

# `lean_pcs_pair(tabs, el, cells, carry)`: the byte table read at `tabs` (`lean_pcs_element`) and the carry `carry[0]`; the two
# hinted elements written at `el[0]`, `el[1]`, the claim's cells `cells[2..5]` and the next carry `carry[1]`.
CONTRACTS = {'lean_pcs_pair': sig(4, 0, pre=[cell(0, [(6, 1)])],
                             preR=[run(cell(0, [(3, 1)]), num(0), num(fnrules.guest_const('BYTE_VALUES')), 1, 0)],
                             post=[cell(0, [(4, 1)]), cell(1, [(4, 1)]), cell(2, [(5, 1)]), cell(3, [(5, 1)]),
                                   cell(4, [(5, 1)]), cell(1, [(6, 1)])])}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

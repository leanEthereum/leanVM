"""`sp_layer`'s contract (`sigc.py`)."""
from sigseed import sig, cell, num, run
from fnrules import guest_const

# `sp_layer(c0, t, kp, signed0, signed1, tabs, last_lo, last_w)`: reads `tabs[g^v]` for each byte `v` (`byte_value`),
# writes no heap cell; the leaf's two cells in frame cells `10`, `11`.
CONTRACTS = {'sp_layer': sig(range(10), None, [10, 11],
                             preR=[run(cell(0, [(7, 1)]), num(0), num(guest_const('BYTE_VALUES')), 1, 0)])}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

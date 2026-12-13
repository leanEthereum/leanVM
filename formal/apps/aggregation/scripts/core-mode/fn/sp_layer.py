"""`sp_layer`'s contract (`sigc.py`)."""
from sigseed import sig, cell, num, run
from fnrules import guest_const

# `sp_layer(c0, ep1, key, m0, m1, tabs)`: reads `tabs[g^v]` for each byte `v` (`byte_value`), writes no heap cell; the
# leaf's two cells in frame cells `8`, `9`.
CONTRACTS = {'sp_layer': sig(range(8), None, [8, 9],
                             preR=[run(cell(0, [(7, 1)]), num(0), num(guest_const('BYTE_VALUES')), 1, 0)])}

# its own Lean files beside its Functions proofs' `Functions/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

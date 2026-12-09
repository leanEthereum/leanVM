"""`sp_layer`'s contract (`sigc.py`)."""
from sigseed import sig

# `sp_layer(c0, c1, kc, cell, tok, win)`: no heap cell read or written, the last node's token and the window's byte in
# frame cells `8` and `9`.
CONTRACTS = {'sp_layer': sig(range(8), None, [8, 9])}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

"""`sp_layer`'s contract (`sigc.py`)."""
from sigseed import sig

# `sp_layer(c0, c1, kc, m0, m1)`: no heap cell read or written, the key in frame cell `7`.
CONTRACTS = {'sp_layer': sig(range(7), None, [7])}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

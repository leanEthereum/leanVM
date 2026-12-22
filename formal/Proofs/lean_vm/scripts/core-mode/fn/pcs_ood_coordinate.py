"""`pcs_ood_coordinate`'s contract (`sigc.py`)."""
from sigseed import cell, sig

# `pcs_ood_coordinate(tabs, c0, c1, c2, root_end, b)`: the byte's cell of the window tables read at `tabs·b`, the
# coordinate returned.
CONTRACTS = {'pcs_ood_coordinate': sig(range(8), None, [8], pre=[cell(0, [(2, 1), (7, 1)])])}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

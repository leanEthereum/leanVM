"""`lean_pcs_ood_coordinate`'s contract (`sigc.py`)."""
import fnrules
from sigseed import cell, num, run, sig

# `lean_pcs_ood_coordinate(tabs, c0, c1, c2, root_end, b)`: the byte's cell of the window tables read at `tabs·b` and the
# byte table `tabs[g^v] = v`, which `lean_pcs_reverse` reads at the digest's bytes; the coordinate returned.
CONTRACTS = {'lean_pcs_ood_coordinate': sig(range(8), None, [8], pre=[cell(0, [(2, 1), (7, 1)])],
                                       preR=[run(cell(0, [(2, 1)]), num(0),
                                                 num(fnrules.guest_const('BYTE_VALUES')), 1, 0)])}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

"""`lean_pcs_vanish_invs`'s contracts (`sigc.py`): its specializations `lean_pcs_vanish_invs__L{mu}`."""
from sigseed import sig, cell
import fnrules

# `lean_pcs_vanish_invs(invs)`: the `mu` cells `invs·g^t` written, its result in frame cell `3`.
CONTRACTS = {k: sig(range(3), None, [3], post=[cell(t, [(2, 1)]) for t in range(mu)])
             for k, (mu,) in fnrules.shapes('lean_pcs_vanish_invs').items()}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

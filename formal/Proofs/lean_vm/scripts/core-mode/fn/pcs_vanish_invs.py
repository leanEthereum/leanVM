"""`pcs_vanish_invs`'s contracts (`sigc.py`): its specializations `pcs_vanish_invs__L{mu}`."""
from sigseed import sig, cell, run, num
import fnrules

# `pcs_vanish_invs(invs)`: the `mu` cells `invs·g^t` written, its result in frame cell `3`. The cells are stated as a
# run as well: `pcs_glued` passes them to `pcs_basis_row`, which reads a run below a loaded count.
CONTRACTS = {k: sig(range(3), None, [3], post=[cell(t, [(2, 1)]) for t in range(mu)],
                    postR=[run(cell(0, [(2, 1)]), num(0), num(mu), 1, 0)])
             for k, (mu,) in fnrules.shapes('pcs_vanish_invs').items()}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

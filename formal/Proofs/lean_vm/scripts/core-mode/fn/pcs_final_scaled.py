"""`pcs_final_scaled`'s contracts (`sigc.py`): its specializations `pcs_final_scaled__L{yr}`."""
import fnrules
from sigseed import cell, sig


# `pcs_final_scaled(msg, hs)` over `yr` variables: the `2^yr` words of the final polynomial read, the `2^yr` scaled
# words written; its return in frame cell `4`.
def _contract(yr):
    return sig(range(4), None, [4], pre=[cell(j, [(2, 1)]) for j in range(2 ** yr)],
               post=[cell(j, [(3, 1)]) for j in range(2 ** yr)])


CONTRACTS = {k: _contract(*s) for k, s in fnrules.shapes('pcs_final_scaled').items()}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

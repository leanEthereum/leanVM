"""`fold_final_msg`'s contracts (`sigc.py`): its specializations `fold_final_msg__L{n}` of at most two coordinates. The
larger ones keep theirs as written (`CoreMode/Sig/`): the same cells read, the message's words one run at return."""
import fnrules
from sigseed import cell, sig


# `fold_final_msg(msg, point)` over `n` coordinates: the `2^n` message words and the `n` coordinates read, and still
# there at return; its value in frame cell `4`.
def _contract(n):
    cells = [cell(j, [(o, 1)]) for j, o in sorted([(j, 2) for j in range(2 ** n)] + [(j, 3) for j in range(n)])]
    return sig(range(4), None, [4], pre=cells, post=cells)


CONTRACTS = {k: _contract(*s) for k, s in fnrules.shapes('fold_final_msg').items() if s[0] <= 2}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

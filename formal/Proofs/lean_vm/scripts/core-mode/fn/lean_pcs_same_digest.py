"""`lean_pcs_same_digest`'s contract (`sigc.py`): its six parameters are words, and it reads and writes no heap cell."""
from sigseed import sig

# `lean_pcs_same_digest(n0, n1, n2, s0, s1, s2)`, returning nothing
CONTRACTS = {'lean_pcs_same_digest': sig(range(8), None, [])}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

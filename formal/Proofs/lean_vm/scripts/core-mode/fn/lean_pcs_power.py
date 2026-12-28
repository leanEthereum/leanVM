"""`lean_pcs_power`'s contract (`CONTRACTS`): `lean_pcs_power(x, n_g)` reads and writes no heap cell of its caller's."""
from sigseed import sig

# `lean_pcs_power(x, n_g)`: its bits of `n_g` in its own frame; it returns the power
CONTRACTS = {'lean_pcs_power': sig(range(4), None, [4])}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

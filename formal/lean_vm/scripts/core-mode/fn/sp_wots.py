"""`sp_wots`'s contract (`sigc.py`)."""
from sigseed import sig

# `sp_wots(seed_lo, c1, c2, enc_lo, enc_hi, side)`: values only, its chains and its leaf's hash in its own frame; it
# returns the leaf's two cells and its side's bit.
CONTRACTS = {'sp_wots': sig(range(8), None, [8, 9, 10])}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = [
    'LeanVM/Guest/B1/Sig/SpWots*.lean',
]

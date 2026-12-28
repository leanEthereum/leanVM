"""`lean_pcs_absorb_pair`'s contract (`sigc.py`)."""
import fnrules
from sigseed import cell, sig

STATE = fnrules.guest_const('KECCAK_STATE')
# the cells of two blocks
PAIR = 17

# `lean_pcs_absorb_pair(blk, st)`: the pair's cells read at `blk` and the state's at `st`, the next record's written after it.
CONTRACTS = {'lean_pcs_absorb_pair': sig(range(4), None, [],
                                    pre=[cell(j, [(2, 1)]) for j in range(PAIR)]
                                    + [cell(j, [(3, 1)]) for j in range(STATE)],
                                    post=[cell(STATE + j, [(3, 1)]) for j in range(STATE)])}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

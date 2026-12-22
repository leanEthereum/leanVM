"""`pcs_keccak_tail`'s contracts (`sigc.py`): its specializations `pcs_keccak_tail__L{s}`."""
import fnrules
from sigseed import cell, sig

STATE = fnrules.guest_const('KECCAK_STATE')
# the cells a block starts in: a tail is `s % HALF` whole cells past its last whole block, which is one more block
# past the pairs from `s = HALF` on
HALF = 9


def contract(s):
    """The state's cells read at `st`, the cells of the whole block, if any, and of the last one read at `blk`; the
    three digest cells returned."""
    cells = s % HALF + 1 + (HALF - 1) * (s // HALF)
    return sig(range(2 + 4), None, [2 + 4 + i for i in range(3)],
               pre=[cell(j, [(2, 1)]) for j in range(STATE)] + [cell(j, [(3, 1)]) for j in range(cells)])


# `pcs_keccak_tail(st, blk, pad0, pad1)` at the tail `s`.
CONTRACTS = {k: contract(s) for k, (s,) in fnrules.shapes('pcs_keccak_tail').items()}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

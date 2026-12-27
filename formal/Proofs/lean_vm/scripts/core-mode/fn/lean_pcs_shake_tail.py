"""`lean_pcs_shake_tail`'s contracts (`sigc.py`): its specializations `lean_pcs_shake_tail__L{s}`."""
import fnrules
from sigseed import cell, sig

STATE = fnrules.guest_const('KECCAK_STATE')
# the cells a block starts in: a tail is `s % HALF` whole cells past its last whole block, which is one more block
# past the pairs from `s = HALF` on
HALF = 9


def cells(s):
    """The message cells the tail `s` reads at `blk`: the whole block's, if any, and the last one's."""
    return s % HALF + 1 + (HALF - 1) * (s // HALF)


def _xpre(k, s):
    """The message's cells at `blk`, one run exempt at entry, over no ghost."""
    blk = fnrules.I.CORE[fnrules.I.callee(k)][0][1]
    return (), [((((blk, 1),), 0), 1, ((), 0), ((), cells(s)))]


# `lean_pcs_shake_tail(st, blk, pad)` at the tail `s`: the state's cells read at `st`, the three state cells returned. The
# message's cells read at `blk` are its semantic contract's (`CoreMode/Fam/HashSemDefs.lean`): which tail runs is the
# caller's runtime selector, so no caller's static contract states them.
CONTRACTS = {k: sig(range(5), None, [5, 6, 7], pre=[cell(j, [(2, 1)]) for j in range(STATE)])
             for k in fnrules.shapes('lean_pcs_shake_tail')}
SEM_XPRE = {k: (lambda k=k, s=s: _xpre(k, s)) for k, (s,) in fnrules.shapes('lean_pcs_shake_tail').items()}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

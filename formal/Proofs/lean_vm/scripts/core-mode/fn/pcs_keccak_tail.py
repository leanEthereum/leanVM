"""`pcs_keccak_tail`'s contracts (`sigc.py`): its specializations `pcs_keccak_tail__L{s}`."""
import fnrules
from sigseed import cell, sig

STATE = fnrules.guest_const('KECCAK_STATE')
# the cells a block starts in: a tail is `s % HALF` whole cells past its last whole block, which is one more block
# past the pairs from `s = HALF` on
HALF = 9


def cells(s):
    """The message cells the tail `s` reads at `blk`: the whole block's, if any, and the last one's."""
    return s % HALF + 1 + (HALF - 1) * (s // HALF)


def contracts(name, params):
    """The tails `name__L{s}`, `(st, blk, pad...)` of `params` parameters: the state's cells read at `st`, the three
    digest cells returned. The message's cells read at `blk` are its semantic contract's
    (`CoreMode/Fam/HashSemDefs.lean`): which tail runs is the caller's runtime selector, so no caller's static contract
    states them."""
    return {k: sig(range(2 + params), None, [2 + params + i for i in range(3)],
                   pre=[cell(j, [(2, 1)]) for j in range(STATE)]) for k in fnrules.shapes(name)}


def _xpre(k, s):
    """The message's cells at `blk`, one run exempt at entry, over no ghost."""
    blk = fnrules.I.CORE[fnrules.I.callee(k)][0][1]
    return (), [((((blk, 1),), 0), 1, ((), 0), ((), cells(s)))]


def xpres(name):
    """`SEM_XPRE`'s entries of the tails `name__L{s}`."""
    return {k: (lambda k=k, s=s: _xpre(k, s)) for k, (s,) in fnrules.shapes(name).items()}


# `pcs_keccak_tail(st, blk, pad0, pad1)` at the tail `s`
CONTRACTS = contracts('pcs_keccak_tail', 4)
SEM_XPRE = xpres('pcs_keccak_tail')

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

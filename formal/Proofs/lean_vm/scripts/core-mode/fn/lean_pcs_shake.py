"""`lean_pcs_shake`'s contract (`sigc.py`)."""
import fnrules
from sigseed import sig

# the cells of two blocks
PAIR = 17


def _xpre():
    """The pairs' cells `lean_pcs_absorb` reads at `msg`, runs exempt at entry, over no ghost."""
    msg, pairs = fnrules.I.CORE[fnrules.I.callee('lean_pcs_shake')][0][:2]
    return (), [((((msg, 1),), j), PAIR, ((), 0), (((pairs, 1),), 0)) for j in range(PAIR)]


# `lean_pcs_shake(msg, pairs_g, sel, pad)`: the three state cells returned. The message's cells read at `msg` are its
# semantic contract's (`CoreMode/Fam/HashSemDefs.lean`): how many the tail reads is `sel`'s runtime value.
CONTRACTS = {'lean_pcs_shake': sig(range(6), None, [6, 7, 8])}
SEM_XPRE = {'lean_pcs_shake': _xpre}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

# its exponent fact (`Res.expFacts`, `ExpOk`): the number of pairs, which `lean_pcs_absorb` range checks
EXP_FACTS = fnrules.lean_def('lean_pcs_shake', 'Data', 'expFacts')

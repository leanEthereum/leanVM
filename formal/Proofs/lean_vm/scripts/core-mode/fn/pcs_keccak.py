"""`pcs_keccak`'s contract (`sigc.py`)."""
import fnrules
from sigseed import sig

# the cells of two blocks
PAIR = 17


def contract(params):
    """A hash `(msg, pairs_g, sel, pad...)` of `params` parameters: the three digest cells returned. The message's
    cells read at `msg` are its semantic contract's (`CoreMode/Fam/HashSemDefs.lean`): how many the tail reads is
    `sel`'s runtime value."""
    return sig(range(2 + params), None, [2 + params + i for i in range(3)])


def xpre(name):
    """`SEM_XPRE`'s entry of the hash `name`: the pairs' cells `pcs_absorb` reads at `msg`, runs exempt at entry, over
    no ghost."""
    def f():
        msg, pairs = fnrules.I.CORE[fnrules.I.callee(name)][0][:2]
        return (), [((((msg, 1),), j), PAIR, ((), 0), (((pairs, 1),), 0)) for j in range(PAIR)]
    return f


# `pcs_keccak(msg, pairs_g, sel, pad0, pad1)`
CONTRACTS = {'pcs_keccak': contract(5)}
SEM_XPRE = {'pcs_keccak': xpre('pcs_keccak')}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

# its exponent fact (`Res.expFacts`, `ExpOk`): the number of pairs, which `pcs_absorb` range checks
EXP_FACTS = fnrules.lean_def('pcs_keccak', 'Data', 'expFacts')

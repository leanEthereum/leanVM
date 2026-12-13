"""`batch_sumcheck`'s rules: its contract (`CONTRACTS`) and the sponge it carries (`sigc.SPONGE`)."""
import fnrules
from sigseed import sig, cell, num, run

# the round count it is specialized at: the bytecode's variables
ROUNDS = {'batch_sumcheck__L23': 23}


def _rounds(n):
    """`batch_sumcheck(fs0, msgs, running, point)`, `n` rounds: two message words a round from `msgs`, the point's
    first `n` cells written; it returns the sponge and the claim."""
    return sig(
        range(6), None, [6, 7],
        pre=[cell(k, [(3, 1)]) for k in range(2 * n)],
        post=[cell(k, [(5, 1)]) for k in range(n)],
        postR=[run(cell(0, [(3, 1)]), num(0), num(2 * n), 1, 0), run(cell(0, [(5, 1)]), num(0), num(n), 1, 0)])


CONTRACTS = {k: _rounds(n) for k, n in ROUNDS.items()}

# a pointer to the sponge at entry (parameter 0), one to the next sponge returned (return 0)
SPONGE = {k: (0, 0) for k in fnrules.names('batch_sumcheck')}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

"""`keccak_plain_rounds`' rules: its contracts (`CONTRACTS`), one per round count."""
import fnrules
from sigseed import sig, cell, num, run

# the round counts it is specialized at: the opening's pack rounds and its slot rounds
ROUNDS = {'keccak_plain_rounds__L4': 4, 'keccak_plain_rounds__L6': 6}


def _rounds(n):
    """`keccak_plain_rounds(fs0, cursor, value, point, tabs)`, `n` rounds: two stream words a round from the cursor,
    the point's first `n` cells written; it returns the sponge, the cursor `2n` words on and the value."""
    return sig(
        range(7), None, [7, 8, 9],
        pre=[cell(k, [(3, 1)]) for k in range(2 * n)],
        post=[cell(k, [(5, 1)]) for k in range(n)],
        postR=[run(cell(0, [(3, 1)]), num(0), num(2 * n), 1, 0)],
        retV=['(8, %s)' % cell(2 * n, [(3, 1)])])


CONTRACTS = {k: _rounds(n) for k, n in ROUNDS.items()}

# a pointer to the sponge at entry (parameter 0), one to the next sponge returned (return 0) (`sigc.SPONGE`)
SPONGE = {k: (0, 0) for k in fnrules.names('keccak_plain_rounds')}

# its own Lean files beside its Functions proofs' `Functions/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

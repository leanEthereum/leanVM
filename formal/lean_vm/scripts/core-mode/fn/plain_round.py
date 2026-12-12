"""`plain_round`'s rules: its contract (`CONTRACTS`) and the sponge it carries (`sigc.SPONGE`)."""
import fnrules
from sigseed import sig, cell

# `plain_round(fs0, cursor, claim)`: the round's two stream words read from the cursor, kept; it returns the sponge,
# the cursor two words on, the claim and the challenge
CONTRACTS = {f: sig(range(5), None, [5, 6, 7, 8], pre=[cell(k, [(3, 1)]) for k in range(2)],
                    post=[cell(k, [(3, 1)]) for k in range(2)], retV=['(6, %s)' % cell(2, [(3, 1)])])
             for f in fnrules.names('plain_round')}

# `plain_round(fs0, cursor, claim)`: a pointer to the sponge at entry (parameter 0), one to the next sponge returned
# (return 0)
SPONGE = {k: (0, 0) for k in fnrules.names('plain_round')}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

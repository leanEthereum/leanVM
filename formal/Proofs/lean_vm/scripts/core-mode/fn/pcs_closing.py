"""`pcs_closing`'s contracts (`CONTRACTS`), one per number of variables, and the sponge it carries (`sigc.SPONGE`)."""
import fnrules
from sigseed import sig, cell, num, run


def _closing(yr):
    """`pcs_closing(fs0, cursor, claim, tail)`, `yr` rounds (`plain_round`): two stream words a round from the cursor,
    the `yr` challenges written to `tail`; it returns the sponge and the claim."""
    return sig(
        range(6), None, [6, 7],
        pre=[cell(k, [(3, 1)]) for k in range(2 * yr)],
        post=[cell(k, [(5, 1)]) for k in range(yr)],
        postR=[run(cell(0, [(3, 1)]), num(0), num(2 * yr), 1, 0)])


CONTRACTS = {k: _closing(yr) for k, (yr,) in fnrules.shapes('pcs_closing').items()}

# a pointer to the sponge at entry (parameter 0), one to the next sponge returned (return 0) (`sigc.SPONGE`)
SPONGE = {k: (0, 0) for k in fnrules.names('pcs_closing')}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

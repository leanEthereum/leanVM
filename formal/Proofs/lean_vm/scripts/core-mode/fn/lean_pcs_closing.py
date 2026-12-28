"""`lean_pcs_closing`'s contracts (`CONTRACTS`), one per number of variables, and the sponge it carries (`sigc.SPONGE`)."""
import fnrules
from sigseed import sig, cell, num, run


def _closing(yr):
    """`lean_pcs_closing(fs0, cursor, claim, tail, msg)`, `yr` rounds (`plain_round`): two stream words a round from the
    cursor, the `yr` challenges written to `tail`, the final polynomial's `2^yr` words read at `msg`
    (`fold_final_msg`); it returns the claim and the polynomial at the challenges."""
    return sig(
        range(7), None, [7, 8],
        pre=[cell(k, [(3, 1)]) for k in range(2 * yr)] + [cell(j, [(6, 1)]) for j in range(2 ** yr)],
        post=[cell(k, [(5, 1)]) for k in range(yr)],
        postR=[run(cell(0, [(3, 1)]), num(0), num(2 * yr), 1, 0)])


CONTRACTS = {k: _closing(yr) for k, (yr,) in fnrules.shapes('lean_pcs_closing').items()}

# a pointer to the sponge at entry (parameter 0) (`sigc.SPONGE`)
SPONGE = {k: (0, None) for k in fnrules.names('lean_pcs_closing')}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

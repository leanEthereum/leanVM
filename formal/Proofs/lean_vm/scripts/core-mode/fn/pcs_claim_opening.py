"""`pcs_claim_opening`'s contract (`sigc.py`): `pcs_claim_opening(hl, tabs)`, one claim's bytes and hashes
(`pcs_claim`) and its opening (`pcs_open`): the window and split tables read at `tabs`, as the opening's levels read
them (`fn/pcs_level.py`'s `tabs`); the claim hash's five cells written at `hl`. The claim's point and its
out-of-domain point, which `pcs_open` reads as runs, are `pcs_claim`'s guarantees."""
import fnrules
from sigseed import cell, sig

CONTRACTS = {'pcs_claim_opening': sig(range(4), None, [], preR=fnrules.rule('pcs_level').tabs(3),
                                      post=[cell(j, [(2, 1)]) for j in range(5)])}


def arg_bound_mono(k, x):
    """The exponent bound, plus one, of the hinted size selector `nsel`, range checked below `PCS_N_SIZES`: `pcs_open`
    bounds the point's runs by it past `PCS_MIN_VARIABLES`."""
    if fnrules.I.callee(k) == 'pcs_claim_opening' and x == fnrules.val('pcs_claim_opening', 'nsel'):
        return fnrules.guest_const('PCS_N_SIZES')
    return None


# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

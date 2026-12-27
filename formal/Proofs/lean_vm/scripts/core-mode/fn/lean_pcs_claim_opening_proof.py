"""`lean_pcs_claim_opening_proof`'s contract (`sigc.py`): `lean_pcs_claim_opening_proof(hl, tabs)`, one claim's bytes and hashes
(`lean_pcs_claim`) and its opening (`lean_pcs_open`): the window and split tables read at `tabs`, as the opening's levels read
them (`fn/lean_pcs_level.py`'s `tabs`); the claim hash's five cells written at `hl`. The claim's point and its
out-of-domain point, which `lean_pcs_open` reads as runs, are `lean_pcs_claim`'s guarantees."""
import fnrules
from sigseed import cell, sig

CONTRACTS = {'lean_pcs_claim_opening_proof': sig(range(4), None, [], preR=fnrules.rule('lean_pcs_level').tabs(3),
                                      post=[cell(j, [(2, 1)]) for j in range(5)])}


def arg_bound_mono(k, x):
    """The exponent bound, plus one, of the hinted size selector `nsel`, range checked below `LEAN_PCS_N_SIZES`: `lean_pcs_open`
    bounds the point's runs by it past `LEAN_PCS_MIN_VARIABLES`."""
    if fnrules.I.callee(k) == 'lean_pcs_claim_opening_proof' and x == fnrules.val('lean_pcs_claim_opening_proof', 'nsel'):
        return fnrules.guest_const('LEAN_PCS_N_SIZES')
    return None


# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

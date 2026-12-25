"""`pcs_shake`'s contract (`sigc.py`), as `pcs_keccak`'s (`fn/pcs_keccak.py`)."""
import fnrules

_K = fnrules.rule('pcs_keccak')

# `pcs_shake(msg, pairs_g, sel, pad)`
CONTRACTS = {'pcs_shake': _K.contract(4)}
SEM_XPRE = {'pcs_shake': _K.xpre('pcs_shake')}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

# its exponent fact (`Res.expFacts`, `ExpOk`): the number of pairs, which `pcs_absorb` range checks
EXP_FACTS = fnrules.lean_def('pcs_shake', 'Data', 'expFacts')

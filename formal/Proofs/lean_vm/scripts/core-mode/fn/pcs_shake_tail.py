"""`pcs_shake_tail`'s contracts (`sigc.py`): its specializations `pcs_shake_tail__L{s}`, as `pcs_keccak_tail`'s
(`fn/pcs_keccak_tail.py`)."""
import fnrules

_K = fnrules.rule('pcs_keccak_tail')

# `pcs_shake_tail(st, blk, pad)` at the tail `s`
CONTRACTS = _K.contracts('pcs_shake_tail', 3)
SEM_XPRE = _K.xpres('pcs_shake_tail')

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

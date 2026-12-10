"""`claim_list_last`'s rules: its contracts (`claim_list_chain`'s helpers)."""
import fnrules

# `claim_list_last__L{k}_L{f}(state, blk)`: the record's state unless fresh, `k` claims written at `blk`
_C = fnrules.rule('claim_list_chain')
CONTRACTS = {'claim_list_last__L%d_L%d' % (k, f): _C._last(k, f) for k in range(_C._GROUP) for f in range(2)}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

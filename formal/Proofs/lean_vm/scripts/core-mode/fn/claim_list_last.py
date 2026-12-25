"""`claim_list_last`'s rules: its contracts (`claim_list_chain`'s helpers)."""
import fnrules

# `claim_list_last__L{k}(state, slots)`: the record's state, `k` claims written in the slots from `slots`
_C = fnrules.rule('claim_list_chain')
CONTRACTS = {'claim_list_last__L%d' % k: _C._last(k) for k in range(_C._GROUP)}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

"""`child_claim_list_last`'s rules: its contracts (`child_claim_list_any`'s helper)."""
import fnrules

# `child_claim_list_last__L{k}(state, entries, region, marks, last)`: the record's state, the caller's table read for
# `k` claims
_A = fnrules.rule('child_claim_list_any')
CONTRACTS = {'child_claim_list_last__L%d' % k: _A._last(k) for k in range(_A._GROUP)}

# its own Lean files beside its Functions proofs' `Functions/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

"""`child_claim_list_last`'s rules: its contracts (`child_claim_list_any`'s helper)."""
import fnrules

# `child_claim_list_last__L{k}_L{f}(state, entries, region, marks, last)`: the record's state unless fresh, the caller's
# table read for `k` claims
_A = fnrules.rule('child_claim_list_any')
CONTRACTS = {'child_claim_list_last__L%d_L%d' % (k, f): _A._last(k, f) for k in range(_A._GROUP) for f in range(2)}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

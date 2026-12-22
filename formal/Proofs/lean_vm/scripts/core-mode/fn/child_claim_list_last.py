"""`child_claim_list_last`'s rules: its contracts (`child_claim_list_any`'s helper)."""
import fnrules

# `child_claim_list_last__L{k}_L{cells}(state, entries, region, marks, last)`: the record's state, the caller's table
# read for `k` entries of `cells` cells
CONTRACTS = {n: fnrules.rule('child_claim_list_any')._last(k, cc)
             for n, (k, cc) in fnrules.shapes('child_claim_list_last').items()}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

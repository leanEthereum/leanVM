"""`claim_list_last`'s rules: its contracts (`claim_list_chain`'s helpers)."""
import fnrules

# `claim_list_last__L{k}_L{cells}(state, blk)`: the record's state, `k` entries of `cells` cells written at `blk`
CONTRACTS = {n: fnrules.rule('claim_list_chain')._last(k, cc) for n, (k, cc) in fnrules.shapes('claim_list_last').items()}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

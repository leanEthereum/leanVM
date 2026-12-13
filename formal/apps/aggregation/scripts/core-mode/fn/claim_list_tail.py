"""`claim_list_tail`'s rules: its contracts (`claim_list_chain`'s helpers)."""
import fnrules

# `claim_list_tail(state, blk, rest)`: the record's state, the claims below `rest` written
CONTRACTS = {'claim_list_tail': fnrules.rule('claim_list_chain')._tail()}

# its own Lean files beside its Functions proofs' `Functions/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

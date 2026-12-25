"""`claim_list_tail`'s rules: its contracts (`claim_list_chain`'s helpers)."""
import fnrules

# `claim_list_tail(state, slots, rest)`: the record's state, the claims below `rest` written
CONTRACTS = {'claim_list_tail': fnrules.rule('claim_list_chain')._tail()}

# its guarantee over its dispatch's selector `rest`: arm `k` writes `k` claims, a run of a slot's stride
FEATURES = {'claim_list_tail': [{'join', 'armsub'}]}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

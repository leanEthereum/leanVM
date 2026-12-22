"""`claim_list_tail`'s rules: its contracts (`claim_list_chain`'s helpers)."""
import fnrules

# `claim_list_tail__L{cells}(state, blk, rest)`: the record's state, the entries below `rest` written
CONTRACTS = {n: fnrules.rule('claim_list_chain')._tail(cc) for n, (cc,) in fnrules.shapes('claim_list_tail').items()}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

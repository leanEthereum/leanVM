"""`claim_list_tail`'s rules: its contracts (`claim_list_chain`'s helpers)."""
import fnrules

# `claim_list_tail__L{f}(state, blk, rest)`: the record's state unless fresh, the claims below `rest` written
CONTRACTS = {'claim_list_tail__L%d' % f: fnrules.rule('claim_list_chain')._tail(f) for f in range(2)}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

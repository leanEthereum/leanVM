"""`statement_digest`'s rules: its contract and its constant count (`scripts/count`)."""
from sigseed import sig, cell, num, run
from fnrules import guest_const

# `defer`'s frame cell, past the `STMT_HEADER` header parameters
_DEFER = 2 + guest_const('STMT_HEADER')
# the deferred words, read at `defer`
_WORDS = guest_const('DEFER_STMT_CELLS')

# `statement_digest(iv_0, .., da_1, defer)`: the deferred words at `defer`, held at entry and at return
CONTRACTS = {'statement_digest': sig(range(_DEFER + 1), None, [_DEFER + 1, _DEFER + 2],
                                     pre=[cell(k, [(_DEFER, 1)]) for k in range(_WORDS)],
                                     postR=[run(cell(0, [(_DEFER, 1)]), num(0), num(_WORDS), 1, 0)])}

# its constant bound in `Count/Static.lean`: order, kind, Lean name (`gen.py static`)
STATIC = {'statement_digest': (1, 'const', 'Sd')}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

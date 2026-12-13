"""`exponent_tables`' rules: its contract and its constant count (`scripts/count`)."""
from sigseed import sig, cell, num, run
from fnrules import lean_def_at

# `exponent_tables()`: the table it returns, its `Functions.expTabN` words written
CONTRACTS = {'exponent_tables': sig(range(2), None, [2], postR=[
    run(cell(0, [(2, 1)]), num(0), num(lean_def_at('Functions/Bits/Tables.lean', 'expTabN')), 1, 0)])}

# its constant bound in `Count/Static.lean`: order, kind, Lean name (`gen.py static`)
STATIC = {'exponent_tables': (0, 'const', 'Exp')}

# its own Lean files beside its function-level proofs' `Functions/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

"""`exponent_tables`' rules: its constant count (`scripts/count`)."""

# its constant bound in `Count/Static.lean`: order, kind, Lean name (`gen.py static`)
STATIC = {'exponent_tables': (0, 'const', 'Exp')}

# its own Lean files beside its function-level proofs' `Functions/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

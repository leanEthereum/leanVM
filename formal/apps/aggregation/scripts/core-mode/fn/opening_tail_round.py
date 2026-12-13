"""`opening_tail_round`'s rules: the sponge it carries (`sigc.SPONGE`)."""
import fnrules

# `opening_tail_round(fs0, cursor, claim, tabs)`: a pointer to the sponge at entry (parameter 0), one to the next
# sponge returned (return 0)
SPONGE = {k: (0, 0) for k in fnrules.names('opening_tail_round')}

# its own Lean files beside its Functions proofs' `Functions/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

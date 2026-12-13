"""`opening_message`'s rules: the sponge it carries (`sigc.SPONGE`)."""
import fnrules

# `opening_message(fs0, cursor, out)`: a pointer to the sponge at entry (parameter 0), one to the next sponge returned
# (return 2)
SPONGE = {k: (0, 2) for k in fnrules.names('opening_message')}

# its own Lean files beside its Functions proofs' `Functions/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

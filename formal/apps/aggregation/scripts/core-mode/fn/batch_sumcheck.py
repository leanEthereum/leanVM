"""`batch_sumcheck`'s rules: the sponge it carries (`sigc.SPONGE`)."""
import fnrules

# `batch_sumcheck(fs0, msgs, running, point, tabs)`: a pointer to the sponge at entry (parameter 0), one to the next
# sponge returned (return 0)
SPONGE = {k: (0, 0) for k in fnrules.names('batch_sumcheck')}

# its own Lean files beside its Functions proofs' `Functions/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

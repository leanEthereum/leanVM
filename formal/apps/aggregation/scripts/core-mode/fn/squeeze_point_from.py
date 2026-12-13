"""`squeeze_point_from`'s rules: the sponge it carries (`sigc.SPONGE`)."""
import fnrules

# `squeeze_point_from(fs0, first, point)`: a pointer to the sponge at entry (parameter 0), one to the next sponge
# returned (return 0)
SPONGE = {k: (0, 0) for k in fnrules.names('squeeze_point_from')}

# its own Lean files beside its Functions proofs' `Functions/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

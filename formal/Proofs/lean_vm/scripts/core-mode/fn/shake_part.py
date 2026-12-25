"""`shake_part`'s contracts (`sigc.py`): its specializations `shake_part__L{a}`."""
import fnrules


def levels(a):
    """The levels of the part `a = 2^L - 2 + bits`: `L`."""
    return 5 if a >= 30 else 4 if a >= 14 else 3 if a >= 6 else 2 if a >= 2 else 1


# `shake_part(node)`: `shake_window`'s contract over the part's levels (`fn/shake_window.py`).
CONTRACTS = {k: fnrules.rule('shake_window').contract(levels(a)) for k, (a,) in fnrules.shapes('shake_part').items()}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

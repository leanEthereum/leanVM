"""`shake_part`'s contracts (`sigc.py`): its specializations `shake_part__L{a}`."""
import fnrules
from sigseed import cell, sig

BLK, SIB = (fnrules.guest_const(c) for c in ('PCS_BLK', 'PCS_SIB'))


def levels(a):
    """The levels of the part `a = 2^L - 2 + bits`: `L`."""
    return 5 if a >= 30 else 4 if a >= 14 else 3 if a >= 6 else 2 if a >= 2 else 1


def run_cells(n):
    """The cells behind the returned run's address that a caller reads: the node entering the part, then each
    level's hinted sibling and the node above it."""
    return sorted(set(range(3)) | {BLK * r + SIB + j for r in range(n) for j in range(3)}
                  | {BLK * (r + 1) + j for r in range(n) for j in range(3)})


# `shake_part(node)`: `node`'s three cells read; the run's address returned in frame cell `3`, the run's cells
# behind it, over the part's levels.
CONTRACTS = {k: sig(range(3), None, [3], pre=[cell(j, [(2, 1)]) for j in range(3)],
                    post=[cell(o, [(3, 1)]) for o in run_cells(levels(a))])
             for k, (a,) in fnrules.shapes('shake_part').items()}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

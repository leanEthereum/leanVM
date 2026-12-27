"""`shake_window`'s contracts (`sigc.py`): its specializations `shake_window__L{k}`."""
import fnrules
from sigseed import cell, sig

QW, BLK, SIB = (fnrules.guest_const(c) for c in ('QW', 'LEAN_PCS_BLK', 'LEAN_PCS_SIB'))


def run_cells(levels):
    """The cells behind the returned run's address that a caller reads: the node entering the window, then each
    level's hinted sibling and the node above it."""
    return sorted(set(range(3)) | {BLK * r + SIB + j for r in range(levels) for j in range(3)}
                  | {BLK * (r + 1) + j for r in range(levels) for j in range(3)})


def contract(levels):
    """`node`'s three cells read; the run's address returned in frame cell `3`, the run's cells behind it."""
    return sig(range(3), None, [3], pre=[cell(j, [(2, 1)]) for j in range(3)],
               post=[cell(o, [(3, 1)]) for o in run_cells(levels)])


# `shake_window(node)`: `QW` levels, whatever the order bits.
CONTRACTS = {k: contract(QW) for k in fnrules.shapes('shake_window')}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

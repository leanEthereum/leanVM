"""`pcs_glued`'s contract (`sigc.py`)."""
from sigseed import sig, cell
import fnrules

_LV = [fnrules.guest_const(k) for k in ('LV_QUERIES', 'LV_LAM', 'LV_LAM_INV', 'LV_SCALE', 'LV_OOD')]
_LS = [fnrules.guest_const(k) for k in ('LS_MUSEL', 'LS_MU', 'LS_QB', 'LS_QR')]

# `pcs_glued(lv, ls, pts, pts1, acc)`: the level's glued part read through `lv`, its counts through `ls`, the running
# weight and claim at `acc`'s cells `0`, `1`, the new ones written at `2`, `3`.
CONTRACTS = {'pcs_glued': sig(range(7), None, [],
                              pre=[cell(k, [(2, 1)]) for k in _LV] + [cell(k, [(3, 1)]) for k in _LS] +
                              [cell(k, [(6, 1)]) for k in (0, 1)],
                              post=[cell(k, [(6, 1)]) for k in (2, 3)])}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

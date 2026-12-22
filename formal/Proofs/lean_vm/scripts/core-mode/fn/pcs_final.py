"""`pcs_final`'s contract (`sigc.py`): `pcs_final(lv, ls, pt, tabs, yrsel)`.

The inference's draft (`sigdraft.py`) at its callees' contracts: the record's start and root read through `lv`, the
shape's counts through `ls`, the window tables' runs at `tabs`; the level's fold challenges written at `pt`, and the
first closing challenge after them (the one every arm of `yrsel` writes); the closing claim and the final polynomial's
value returned in frame cells `7` and `8`. What a contract cannot state is left to the shape record's family
(`CoreMode/Fn/pcs_shape/`) and to the stream's: the queries `level_positions` writes against the `n_g` that `pcs_tree`
and `pcs_final_folds` read, the closing challenges past the first, and every read through the cursor loaded from `lv`."""
import fnrules
from sigseed import cell, num, run, sig

_LV = [fnrules.guest_const(k) for k in ('LV_FS', 'LV_CURSOR', 'LV_CLAIM')]
_LS = [fnrules.guest_const(k) for k in ('LS_GRIND', 'LS_SQZ', 'LS_PAIR', 'LS_Q', 'LS_W', 'LS_CAP')]
_ROOT = [fnrules.guest_const(k) for k in ('LV_ROOT_LO', 'LV_ROOT_HI')]
_FOLD = fnrules.guest_const('PCS_FOLD')
# the runs of the window tables an inline `grind_check` and the callees read through `tabs`
TABS = (4, 64, 2, 8, 16, 32, 128)

CONTRACTS = {'pcs_final': sig(range(7), None, [7, 8],
                              pre=[cell(k, [(2, 1)]) for k in _LV] + [cell(k, [(3, 1)]) for k in _LS] +
                              [cell(k, [(2, 1)]) for k in _ROOT],
                              preR=[run(cell(0, [(5, 1)]), num(0), num(n), 1, 0) for n in TABS],
                              post=[cell(_FOLD, [(4, 1)])],
                              postR=[run(cell(0, [(4, 1)]), num(0), num(_FOLD), 1, 0)])}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

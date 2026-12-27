"""`lean_pcs_final`'s contract (`sigc.py`): `lean_pcs_final(lv, ls, pt, tabs, yrsel)`.

The record's start and root read through `lv`, the shape's counts through `ls`, the window and split tables at `tabs`;
the level's fold challenges and the closing challenges after them written at `pt`, one run whose bound is `yrsel`'s
exponent; the closing claim and the final polynomial's value returned in frame cells `7` and `8`. What a contract cannot
state is left to the shape record's family (`CoreMode/Fn/lean_pcs_shape/`) and to the stream's: the queries `level_positions`
writes against the `n_g` that `lean_pcs_tree` and `lean_pcs_final_folds` read, and every read through the cursor loaded from `lv`."""
import fnrules
from sigseed import cell, num, ex, run, sig

_LV = [fnrules.guest_const(k) for k in ('LV_FS', 'LV_CURSOR', 'LV_CLAIM')]
_LS = [fnrules.guest_const(k) for k in ('LS_GRIND', 'LS_SQZ', 'LS_PAIR', 'LS_Q', 'LS_W', 'LS_CAP')]
_ROOT = [fnrules.guest_const(k) for k in ('LV_ROOT_LO', 'LV_ROOT_HI')]
_FOLD = fnrules.guest_const('LEAN_PCS_FOLD')
_L = fnrules.rule('lean_pcs_level')
CONTRACTS = {'lean_pcs_final': sig(range(7), None, [7, 8],
                              pre=[cell(k, [(2, 1)]) for k in _LV] + [cell(k, [(3, 1)]) for k in _LS] +
                              [cell(k, [(2, 1)]) for k in _ROOT] +
                              # the sponge's cells a permutation keeps, behind the record's pointer `lv·g^LV_FS`
                              [_L.sponge(k) for k in _L.SP],
                              # the window and split tables, as a level reads them
                              preR=_L.tabs(5),
                              # the level's challenges, then the closing ones, `yrsel`'s exponent plus one of them
                              postR=[run(cell(0, [(4, 1)]), num(0), ex(6, _FOLD + 1), 1, 0)])}


# ---- the stream (`CoreMode/Fn/lean_pcs_shape/`, the cursor family)

# The opening proof's stream is a value of `lean_pcs_open`, which no parameter reaches: a passed stream (`sem.py`), the run
# `[0, LEAN_PCS_STREAM_CAP)` at the word its callers pass down, its last ghost.
LK_LOOPS = {'lean_pcs_final': fnrules.guest_const('LEAN_PCS_STREAM_CAP')}
ghost, sub = fnrules.rule('lean_pcs_shape').stream_hooks(LK_LOOPS)

# ---- its heap certificate split at the pair selector (`CoreMode.heapOkC`, `HCert.arms`): each pair's arm checked with
# its own `level_positions` arm's guarantees, the records `lean_pcs_tree` and `lean_pcs_final_folds` read up to `n_g`
split, arm_root, res_filter = fnrules.rule('lean_pcs_shape').split_hooks(
    LK_LOOPS, lambda k: (fnrules.val('lean_pcs_final', 'pair'), fnrules.guest_const('LEAN_PCS_PAIRS')))


# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

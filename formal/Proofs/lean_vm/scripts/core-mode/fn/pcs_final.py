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
CONTRACTS = {'pcs_final': sig(range(7), None, [7, 8],
                              pre=[cell(k, [(2, 1)]) for k in _LV] + [cell(k, [(3, 1)]) for k in _LS] +
                              [cell(k, [(2, 1)]) for k in _ROOT] +
                              # the sponge's cells a permutation keeps, behind the record's pointer `lv·g^LV_FS`
                              ['⟨0, %d, [((.hp 2 %d), 1)]⟩' % (k, _LV[0])
                               for k in range(8, fnrules.guest_const('KECCAK_STATE'))],
                              # the window and split tables, as a level reads them
                              preR=fnrules.rule('pcs_level').tabs(5),
                              post=[cell(_FOLD, [(4, 1)])],
                              postR=[run(cell(0, [(4, 1)]), num(0), num(_FOLD), 1, 0)])}


# ---- the stream (`CoreMode/Fn/pcs_shape/`, the cursor family)

# The opening's stream is a local of `pcs_open`, which no parameter reaches: a linked stream (`sem.py`), the run
# `[0, PCS_STREAM_CAP)` at the word the contract's link names (`CoreMode.Own.pcs_shape.sems`).
LK_LOOPS = {'pcs_final': fnrules.guest_const('PCS_STREAM_CAP')}


def ghost(k, r):
    """A residual of the cursor family (`fn/pcs_shape.py`'s `cur_ghost`), its run the stream's."""
    return fnrules.I.callee(k) in LK_LOOPS and fnrules.MODS['pcs_shape'].cur_ghost(fnrules.I.callee(k), r)


def sub(k, c):
    """A read past one of the cursor values, a cell of the stream's run under the site's path (`cur_sub`)."""
    import sem
    if fnrules.I.callee(k) not in LK_LOOPS or sem.lk_res_run(k) is None:
        return None
    return fnrules.MODS['pcs_shape'].cur_sub(fnrules.I.callee(k), c, sem.lk_res_run(k))

# ---- its heap certificate split at the pair selector (`CoreMode.heapOkC`, `HCert.arms`): each pair's arm checked with
# its own `level_positions` arm's guarantees, the records `pcs_tree` and `pcs_final_folds` read up to `n_g`

def split(k):
    """`(x, n)`: the pair selector, loaded from the shape row, and its arms."""
    if fnrules.I.callee(k) not in LK_LOOPS:
        return None
    return fnrules.val('pcs_final', 'pair'), fnrules.guest_const('PCS_PAIRS')


# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

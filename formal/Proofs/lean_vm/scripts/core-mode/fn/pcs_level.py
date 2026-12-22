"""`pcs_level`'s contracts (`sigc.py`): its specializations `pcs_level__L{base}_L{folds}`, `pcs_level(lv, ls, pt, tabs)`.

The inference's draft (`sigdraft.py`) at its callees' contracts: the record's start and root read through `lv`, the
shape's counts through `ls`, the window tables' runs at `tabs`; the level's `folds` challenges written at `pt`, the
record's glue cells and the next record's start written through `lv`, and the thirteen cells of the sponge the next
record's pointer names. What a contract cannot state is left to the shape record's family (`CoreMode/Fn/pcs_shape/`)
and to the stream's: the queries `level_positions` writes against the `n_g` that `pcs_tree` reads, the out-of-domain
point's cells, and every read through the cursor loaded from `lv`."""
import fnrules
from sigseed import cell, num, run, sig

_LV = [fnrules.guest_const(k) for k in ('LV_FS', 'LV_CURSOR', 'LV_CLAIM')]
_LS = [fnrules.guest_const(k) for k in ('LS_GRIND', 'LS_SQZ', 'LS_MUSEL', 'LS_PAIR', 'LS_Q', 'LS_W', 'LS_CAP')]
_ROOT = [fnrules.guest_const(k) for k in ('LV_ROOT_LO', 'LV_ROOT_HI')]
_PCS_LV = fnrules.guest_const('PCS_LV')
# the record's glue cells, then the next record's start
_OUT = list(range(fnrules.guest_const('LV_QUERIES'), _PCS_LV + fnrules.guest_const('LV_ROOT_HI') + 1))
# the runs of the window tables an inline `grind_check` and the callees read through `tabs`, the fold rounds' grind
# the widest (`fn/pcs_fold_rounds.py`'s `_tabs`)
TABS = (4, 64, 2, 8, 16, 32, 128, 2 ** fnrules.guest_const('WIN_TAB_BITS'))
# the sponge's cells a permutation keeps, past a pointer to it (`sigc.SPONGE_CELLS`)
_SP = range(8, fnrules.guest_const('KECCAK_STATE'))


def _state(k):
    """Cell `k` of the sponge behind the next record's pointer, the heap word `lv·g^(PCS_LV + LV_FS)`."""
    return '⟨0, %d, [((.hp 2 %d), 1)]⟩' % (k, _PCS_LV + fnrules.guest_const('LV_FS'))


def _sponge(k):
    """Cell `k` of the sponge behind the record's pointer, the heap word `lv·g^LV_FS`."""
    return '⟨0, %d, [((.hp 2 %d), 1)]⟩' % (k, fnrules.guest_const('LV_FS'))


def _contract(base, folds):
    return sig(range(6), None, [],
               pre=[cell(k, [(2, 1)]) for k in _LV] + [cell(k, [(3, 1)]) for k in _LS] +
               [cell(k, [(2, 1)]) for k in _ROOT] + [_sponge(k) for k in _SP],
               preR=[run(cell(0, [(5, 1)]), num(0), num(n), 1, 0) for n in TABS],
               post=[cell(k, [(2, 1)]) for k in _OUT] + [_state(k) for k in range(13)],
               postR=[run(cell(0, [(4, 1)]), num(0), num(folds), 1, 0)])


CONTRACTS = {k: _contract(*s) for k, s in fnrules.shapes('pcs_level').items()}


# ---- the stream (`CoreMode/Fn/pcs_shape/`, the cursor family)

# The opening's stream is a local of `pcs_open`, which no parameter reaches: a linked stream (`sem.py`), the run
# `[0, PCS_STREAM_CAP)` at the word the contract's link names (`CoreMode.Own.pcs_shape.sems`).
LK_LOOPS = {_k: fnrules.guest_const('PCS_STREAM_CAP') for _k in fnrules.shapes('pcs_level')}


def ghost(k, r):
    """A residual of the cursor family (`fn/pcs_shape.py`'s `cur_ghost`), its run the stream's."""
    return fnrules.I.callee(k) in LK_LOOPS and fnrules.MODS['pcs_shape'].cur_ghost(fnrules.I.callee(k), r)


def sub(k, c):
    """A read past one of the cursor values, a cell of the stream's run under the site's path (`cur_sub`)."""
    import sem
    if fnrules.I.callee(k) not in LK_LOOPS or sem.lk_res_run(k) is None:
        return None
    return fnrules.MODS['pcs_shape'].cur_sub(fnrules.I.callee(k), c, sem.lk_res_run(k))

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

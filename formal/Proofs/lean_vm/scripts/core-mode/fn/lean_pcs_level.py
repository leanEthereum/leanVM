"""`lean_pcs_level`'s contracts (`sigc.py`): its specializations `lean_pcs_level__L{base}_L{folds}`, `lean_pcs_level(lv, ls, pt, tabs)`.

The record's start and root read through `lv`, the shape's counts through `ls`, the window tables' runs at `tabs`; the
level's `folds` challenges written at `pt`, the record's glue cells and the next record's start written through `lv`,
and the next record's pointer to a sponge with the sponge's thirteen cells behind it. What a contract cannot state is
left to the shape record's family (`CoreMode/Fn/lean_pcs_shape/`) and to the stream's: the queries `level_positions` writes
against the `n_g` that `lean_pcs_tree` reads, the out-of-domain point's cells, and every read through the cursor loaded from
`lv`."""
import fnrules
from sigseed import cell, num, run, prun, sig

_LV = [fnrules.guest_const(k) for k in ('LV_FS', 'LV_CURSOR', 'LV_CLAIM')]
_LS = [fnrules.guest_const(k) for k in ('LS_GRIND', 'LS_SQZ', 'LS_MUSEL', 'LS_PAIR', 'LS_Q', 'LS_W', 'LS_CAP')]
_ROOT = [fnrules.guest_const(k) for k in ('LV_ROOT_LO', 'LV_ROOT_HI')]
_LEAN_PCS_LV = fnrules.guest_const('LEAN_PCS_LV')
# the record's glue cells, then the next record's start
_OUT = list(range(fnrules.guest_const('LV_QUERIES'), _LEAN_PCS_LV + fnrules.guest_const('LV_ROOT_HI') + 1))
# the runs of the window tables an inline `grind_check` and the callees read through `tabs`, the fold rounds' grind
# the widest (`fn/lean_pcs_fold_rounds.py`'s `_tabs`)
TABS = (4, 64, 2, 8, 16, 32, 128, 2 ** fnrules.guest_const('WIN_TAB_BITS'))


def tabs(o):
    """What a level reads through `tabs`, frame cell `o`: the window tables' runs, and the split tables past them,
    which its tree's queries read (`fn/lean_pcs_queries.py`'s `reads`)."""
    q = fnrules.rule('lean_pcs_queries')
    return [run(cell(0, [(o, 1)]), num(0), num(n), 1, 0) for n in TABS] + \
        [run(cell(q.SPLIT_TAB, [(o, 1)]), num(0), num(2 * q.SPLIT_TAB_LEN), 1, 0)]


# the sponge's cells a permutation keeps, past a pointer to it (`sigc.SPONGE_CELLS`)
SP = range(8, fnrules.guest_const('KECCAK_STATE'))


# the next record's pointer to its sponge, the heap cell `lv·g^(LEAN_PCS_LV + LV_FS)`: a pointer run of one point, which a
# loop helper's call takes (`loopcc.py`), with the sponge's thirteen cells behind it
_NEXT = run(cell(_LEAN_PCS_LV + fnrules.guest_const('LV_FS'), [(2, 1)]), num(0), num(1), 1, 0)


def sponge(k):
    """Cell `k` of the sponge behind the record's pointer, the heap word `lv·g^LV_FS`."""
    return '⟨0, %d, [((.hp 2 %d), 1)]⟩' % (k, fnrules.guest_const('LV_FS'))


def _contract(base, folds):
    return sig(range(6), None, [],
               pre=[cell(k, [(2, 1)]) for k in _LV] + [cell(k, [(3, 1)]) for k in _LS] +
               [cell(k, [(2, 1)]) for k in _ROOT] + [sponge(k) for k in SP],
               preR=tabs(5),
               post=[cell(k, [(2, 1)]) for k in _OUT],
               postR=[run(cell(0, [(4, 1)]), num(0), num(folds), 1, 0), _NEXT],
               postP=[prun(_NEXT, range(fnrules.guest_const('KECCAK_STATE')))])


CONTRACTS = {k: _contract(*s) for k, s in fnrules.shapes('lean_pcs_level').items()}


# ---- the stream (`CoreMode/Fn/lean_pcs_shape/`, the cursor family)

# The opening proof's stream is a value of `lean_pcs_open`, which no parameter reaches: a passed stream (`sem.py`), the run
# `[0, LEAN_PCS_STREAM_CAP)` at the word its callers pass down, its last ghost.
LK_LOOPS = {_k: fnrules.guest_const('LEAN_PCS_STREAM_CAP') for _k in fnrules.shapes('lean_pcs_level')}
ghost, sub = fnrules.rule('lean_pcs_shape').stream_hooks(LK_LOOPS)

# ---- its heap certificate split at the pair selector (`CoreMode.heapOkC`, `HCert.arms`): each pair's arm checked with
# its own `level_positions` arm's guarantees, the records `lean_pcs_tree` reads up to `n_g`
split, arm_root, res_filter = fnrules.rule('lean_pcs_shape').split_hooks(
    LK_LOOPS, lambda k: (fnrules.valf('lean_pcs_level', 'pair'), fnrules.guest_const('LEAN_PCS_PAIRS')))


# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

"""`lean_pcs_open`'s contracts (`sigc.py`): `lean_pcs_open(nsel, crec, point, oodp, tabs)` and its two loops, over the levels
(`lean_pcs_open_loop0`) and over the glued claims (`lean_pcs_open_loop1`).

`lean_pcs_open` reads the claim record's ten cells at `crec` and the tables at `tabs`. The level loop reads the shape's
rows at `levels·xl^LEAN_PCS_LS` and the chain record at `chain·xl^LEAN_PCS_LV`, its pointer to a sponge with the sponge's cells
behind it, and writes the next record; the glued loop reads of both what `lean_pcs_glued` does, and the running pair at
`acc·xl^2`, and writes the next pair. What a contract cannot state is left to the shape record's
family (`CoreMode/Fn/lean_pcs_shape/`): the level count against the size, and the reads through the shape and the chain
records in `lean_pcs_open` itself."""
import fnrules
from sigseed import cell, num, ex, run, prun, lt, sig

_C = fnrules.guest_const
_LEAN_PCS_LV, _LEAN_PCS_LS, _FOLD = _C('LEAN_PCS_LV'), _C('LEAN_PCS_LS'), _C('LEAN_PCS_FOLD')
# what a level reads of its record: the pointer to its sponge, its cursor, its claim and its root
_LV = [_C(k) for k in ('LV_FS', 'LV_CURSOR', 'LV_CLAIM', 'LV_ROOT_LO', 'LV_ROOT_HI')]
# what a level reads of its shape row
_LS = [_C(k) for k in ('LS_GRIND', 'LS_SQZ', 'LS_MUSEL', 'LS_PAIR', 'LS_Q', 'LS_W', 'LS_CAP')]
# what a level writes: its record's glue cells, then the next record's start
_OUT = range(_C('LV_QUERIES'), _LEAN_PCS_LV + _C('LV_ROOT_HI') + 1)
# what the levels read through `tabs`, the window tables' runs and the split tables, and the sponge's cells a
# permutation keeps, past a pointer to it (`fn/lean_pcs_level.py`)
_tabs, _SP = fnrules.rule('lean_pcs_level').tabs, fnrules.rule('lean_pcs_level').SP


def _open():
    """`lean_pcs_open(nsel, crec, point, oodp, tabs)`: the claim record's ten cells read at `crec`, the claim's point and
    its out-of-domain point, a coordinate a variable (`nsel`'s exponent past `LEAN_PCS_MIN_VARIABLES` of them), the tables."""
    coords = lambda o: run(cell(0, [(o, 1)]), num(0), ex(2, _C('LEAN_PCS_MIN_VARIABLES')), 1, 0)
    return sig(range(7), None, [], pre=[cell(k, [(3, 1)]) for k in (7, 8, 9, 6, 5, 0, 1, 2, 3, 4)],
               preR=_tabs(6) + [coords(4), coords(5)])


def _over(o, k, s):
    """A loop's cell `k` at parameter `o`, `s` cells a step, from the counter to the bound."""
    return run(cell(k, [(o, 1)]), ex(2), ex(3), s, 0)


def _loop0():
    """Its loop over the levels (`xl, last, chain, levels, pt, tabs`): record `xl` of `chain` read, its pointer to a
    sponge with the sponge's cells behind it (a pointer run of one point), the shape rows from `xl` on, the window
    tables; each level's record cells and the next record's start written, the next record's pointer with its
    sponge, and each level's `LEAN_PCS_FOLD` challenges at `pt·g·xl^LEAN_PCS_FOLD`."""
    row = run(cell(_C('LV_FS'), [(2, _LEAN_PCS_LV), (4, 1)]), num(0), num(1), 1, 0)
    nxt = _over(4, _LEAN_PCS_LV + _C('LV_FS'), _LEAN_PCS_LV)
    return sig(range(8), 8, [], pre=[cell(k, [(2, _LEAN_PCS_LV), (4, 1)]) for k in _LV],
               preR=_tabs(7) + [_over(5, k, _LEAN_PCS_LS) for k in _LS] + [row], term=[lt(ex(2), ex(3))],
               postL=[_over(4, k, _LEAN_PCS_LV) for k in _OUT] + [_over(6, 1 + j, _FOLD) for j in range(_FOLD)],
               preP=[prun(row, _SP)],
               postLP=[prun(nxt, range(_C('KECCAK_STATE')))])


def _loop1():
    """Its loop over the glued claims (`xl, last, chain, levels, pt, pt1, acc`): what `lean_pcs_glued` reads of record `xl`
    of `chain` and of the shape's row `xl` (`fn/lean_pcs_glued.py`), and the running pair at `acc·xl^2`; the next pair
    written."""
    g = fnrules.rule('lean_pcs_glued')
    return sig(range(9), 9, [], pre=[cell(k, [(2, 2), (8, 1)]) for k in (0, 1)],
               preR=[_over(4, k, _LEAN_PCS_LV) for k in g.LV] + [_over(5, k, _LEAN_PCS_LS) for k in g.LS],
               term=[lt(ex(2), ex(3))], postL=[_over(8, k, 2) for k in (2, 3)])


CONTRACTS = {
    'lean_pcs_open': _open(),
    'lean_pcs_open_loop0': _loop0(),
    'lean_pcs_open_loop1': _loop1(),
}

# `lean_pcs_open` hints the opening proof's stream and owns it (`sem.py`'s `LK_SRC`): it names the value `stream` as the passed
# stream of level 0, of the levels' loop and of the final level, whose run `[0, LEAN_PCS_STREAM_CAP)` at it its heap check
# meets by the hint's points (`ptsrun-long`). The levels' loop passes its own on to its level (`LK_LOOPS`).
LK_SRC = {'lean_pcs_open': lambda: fnrules.val('lean_pcs_open', 'stream')}
LK_LOOPS = {'lean_pcs_open_loop0': fnrules.guest_const('LEAN_PCS_STREAM_CAP')}
FEATURES = {'lean_pcs_open': [{'ptsrun', 'ptsrun-long'}]}


def arg_bound(k, x):
    """The exponent bound, plus one, of a count `lean_pcs_open` loads from the shape record where it bounds a callee's
    runs: `rest`, the variables past level `0`'s folds, at most `LEAN_PCS_MAX_VARIABLES - LEAN_PCS_FOLD_0` at every size, a
    residual of the rows family (`fn/lean_pcs_shape.py`'s `fam`)."""
    if fnrules.I.callee(k) == 'lean_pcs_open' and x == fnrules.val('lean_pcs_open', 'rest'):
        return fnrules.guest_const('LEAN_PCS_MAX_VARIABLES') - fnrules.guest_const('LEAN_PCS_FOLD_0') + 1
    return None

# ---- its heap certificate split at the size selector (`CoreMode.heapOkC`, `HCert.arms`): each size's arm checked with
# its own `lean_pcs_shape` arm's cells, the shape rows its loops read: the size selector `nsel`, its first parameter
split, arm_root, res_filter = fnrules.rule('lean_pcs_shape').split_hooks(
    {'lean_pcs_open'}, lambda k: (fnrules.I.CORE[k][0][0], _C('LEAN_PCS_N_SIZES')))


# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

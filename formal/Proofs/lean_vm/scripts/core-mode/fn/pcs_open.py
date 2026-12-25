"""`pcs_open`'s contracts (`sigc.py`): `pcs_open(nsel, crec, point, oodp, tabs)` and its two loops, over the levels
(`pcs_open_loop0`) and over the glued claims (`pcs_open_loop1`).

`pcs_open` reads the claim record's ten cells at `crec` and the tables at `tabs`. The level loop reads the shape's
rows at `levels·xl^PCS_LS` and the chain record at `chain·xl^PCS_LV`, its pointer to a sponge with the sponge's cells
behind it, and writes the next record; the glued loop (the inference's draft, `sigdraft.py`, a literal) reads both and
the running pair at `acc·xl^2`, and writes the next pair. What a contract cannot state is left to the shape record's
family (`CoreMode/Fn/pcs_shape/`): the level count against the size, and the reads through the shape and the chain
records in `pcs_open` itself."""
import fnrules
from sigseed import cell, num, ex, run, prun, lt, sig

_C = fnrules.guest_const
_PCS_LV, _PCS_LS, _FOLD = _C('PCS_LV'), _C('PCS_LS'), _C('PCS_FOLD')
# what a level reads of its record: the pointer to its sponge, its cursor, its claim and its root
_LV = [_C(k) for k in ('LV_FS', 'LV_CURSOR', 'LV_CLAIM', 'LV_ROOT_LO', 'LV_ROOT_HI')]
# what a level reads of its shape row
_LS = [_C(k) for k in ('LS_GRIND', 'LS_SQZ', 'LS_MUSEL', 'LS_PAIR', 'LS_Q', 'LS_W', 'LS_CAP')]
# what a level writes: its record's glue cells, then the next record's start
_OUT = range(_C('LV_QUERIES'), _PCS_LV + _C('LV_ROOT_HI') + 1)
# the sponge's cells a permutation keeps, past a pointer to it (`sigc.SPONGE_CELLS`)
_SP = range(8, _C('KECCAK_STATE'))


# what the levels read through `tabs`: the window tables' runs and the split tables (`fn/pcs_level.py`)
_tabs = fnrules.rule('pcs_level').tabs


def _open():
    """`pcs_open(nsel, crec, point, oodp, tabs)`: the claim record's ten cells read at `crec`, the claim's point and
    its out-of-domain point, a coordinate a variable (`nsel`'s exponent past `PCS_MIN_VARIABLES` of them), the tables."""
    coords = lambda o: run(cell(0, [(o, 1)]), num(0), ex(2, _C('PCS_MIN_VARIABLES')), 1, 0)
    return sig(range(7), None, [], pre=[cell(k, [(3, 1)]) for k in (7, 8, 9, 6, 5, 0, 1, 2, 3, 4)],
               preR=_tabs(6) + [coords(4), coords(5)])


def _loop0():
    """Its loop over the levels (`xl, last, chain, levels, pt, tabs`): record `xl` of `chain` read, its pointer to a
    sponge with the sponge's cells behind it (a pointer run of one point), the shape rows from `xl` on, the window
    tables; each level's record cells and the next record's start written, the next record's pointer with its
    sponge, and each level's `PCS_FOLD` challenges at `pt·g·xl^PCS_FOLD`."""
    over = lambda o, k, s: run(cell(k, [(o, 1)]), ex(2), ex(3), s, 0)
    row = run(cell(_C('LV_FS'), [(2, _PCS_LV), (4, 1)]), num(0), num(1), 1, 0)
    nxt = over(4, _PCS_LV + _C('LV_FS'), _PCS_LV)
    return sig(range(8), 8, [], pre=[cell(k, [(2, _PCS_LV), (4, 1)]) for k in _LV],
               preR=_tabs(7) + [over(5, k, _PCS_LS) for k in _LS] + [row], term=[lt(ex(2), ex(3))],
               postL=[over(4, k, _PCS_LV) for k in _OUT] + [over(6, 1 + j, _FOLD) for j in range(_FOLD)],
               preP=[prun(row, _SP)],
               postLP=[prun(nxt, range(_C('KECCAK_STATE')))])


CONTRACTS = {
    'pcs_open': _open(),
    'pcs_open_loop0': _loop0(),
    'pcs_open_loop1':
        '[0, 1, 2, 3, 4, 5, 6, 7, 8], (some 9), [⟨0, 0, [((.fr 2), 2), ((.fr 8), 1)]⟩, ⟨0, 1, [((.fr 2), 2), ((.fr 8), 1)]⟩], [⟨⟨0, 5, [((.fr 4), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 6, [((.fr 4), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 7, [((.fr 4), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 8, [((.fr 4), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 9, [((.fr 4), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 8, [((.fr 5), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 9, [((.fr 5), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 1, [((.fr 5), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 2, [((.fr 5), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩], [((.ex (.fr 2) 0), (.ex (.fr 3) 0))], [], [], [], [⟨⟨0, 2, [((.fr 8), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 2, 0⟩, ⟨⟨0, 3, [((.fr 8), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 2, 0⟩], [], [], [], [], [], []',
}

# `pcs_open` hints the opening's stream and owns it (`sem.py`'s `LK_SRC`): it names the value `stream` as the passed
# stream of level 0, of the levels' loop and of the final level, whose run `[0, PCS_STREAM_CAP)` at it its heap check
# meets by the hint's points (`ptsrun-long`). The levels' loop passes its own on to its level (`LK_LOOPS`).
LK_SRC = {'pcs_open': lambda: fnrules.val('pcs_open', 'stream')}
LK_LOOPS = {'pcs_open_loop0': fnrules.guest_const('PCS_STREAM_CAP')}
FEATURES = {'pcs_open': [{'ptsrun', 'ptsrun-long'}]}


def arg_bound(k, x):
    """The exponent bound, plus one, of a count `pcs_open` loads from the shape record where it bounds a callee's
    runs: `rest`, the variables past level `0`'s folds, at most `PCS_MAX_VARIABLES - PCS_FOLD_0` at every size, a
    residual of the rows family (`fn/pcs_shape.py`'s `fam`)."""
    if fnrules.I.callee(k) == 'pcs_open' and x == fnrules.val('pcs_open', 'rest'):
        return fnrules.guest_const('PCS_MAX_VARIABLES') - fnrules.guest_const('PCS_FOLD_0') + 1
    return None

# ---- its heap certificate split at the size selector (`CoreMode.heapOkC`, `HCert.arms`): each size's arm checked with
# its own `pcs_shape` arm's cells, the shape rows its loops read

def split(k):
    """`(x, n)`: the size selector `nsel`, its first parameter, and its arms."""
    if fnrules.I.callee(k) != 'pcs_open':
        return None
    return fnrules.I.CORE[k][0][0], _C('PCS_N_SIZES')


def arm_root(k):
    """Each arm starts on the path holding its arm's condition (`HCert.rooted`): its residuals are stated under it, for
    the rows family, which takes them at the rows of that arm."""
    return fnrules.I.callee(k) == 'pcs_open'


_SIGS = {}


def res_filter(k, r):
    """The residuals the solver states at it are of a family: a fact of the pass that no family takes is left to the
    families' own facts, stated under the arm (`callcres.fam_facts`)."""
    if fnrules.I.callee(k) != 'pcs_open':
        return True
    import callcres
    if not _SIGS:
        import route
        _SIGS.update(route.sigs())
    return callcres.res_ok(k, [r], _SIGS)


# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

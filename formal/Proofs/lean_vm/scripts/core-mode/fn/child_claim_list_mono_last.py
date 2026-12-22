"""`child_claim_list_mono_last`'s rules: the ghost family `ml`. The guest specializes it on the entries left and on an
entry's cells: `child_claim_list_mono_last__L{k}_L{cells}`."""
from fnrules import I, lean_def, guest_const, shapes
from sigseed import cell, num, run, sig  # noqa: F401

_ST = guest_const('KECCAK_STATE')
# its specializations, each with its entries left and its entries' cells
SHAPES = shapes('child_claim_list_mono_last')


def _last(k, cc):
    """`child_claim_list_mono_last__L{k}_L{cc}(rec, region, mark, limit)`: the record's state and walk, the caller's
    table (its cell `2`, below its `limit`, its cell `5`, `cc` cells an entry) read for `k` entries."""
    st = [run(cell(0, [(2, 1)]), num(0), num(_ST + 2), 1, 0)]
    table = [run('⟨0, 0, [((.hp 1 2), 1)]⟩', num(0), '(.ex (.hp 1 5) 0)', cc, d) for d in range(cc)]
    return sig(range(6), None, [6, 7], preR=st + (table if k else []), postR=st)


CONTRACTS = {n: _last(k, cc) for n, (k, cc) in SHAPES.items()}


# its reads' shape (`CoreMode.mlSub`) and its links (`CoreMode.mlGl`) by the entry's cells, as its Lean data says: an
# entry's cells, the walk's entry, first gap, the gaps' stride, the bound parameter, the caller's cells linked
# `(d, slot, k)`
ML_SHAPES = {e[0]: e for e in lean_def('child_claim_list_mono_last', 'Data', 'mlShapes')}


def ml_k(k):
    """`CoreMode.mlK`: `(k, shape)` for `child_claim_list_mono_last__L{k}_L{cells}`, `1 ≤ k < 17`, else None."""
    s = SHAPES.get(I.callee(k))
    return (s[0], ML_SHAPES[s[1]]) if s is not None and 1 <= s[0] < 17 else None


def sub(k, c):
    """`CoreMode.mlSub`: its read of entry `jj`'s cell `c`, the run of its caller's table (its ghost, stride the
    entry's cells, below the exponent of its parameter `limit`), or None."""
    e = ml_k(k)
    if e is None:
        return None
    kk, (cc, ent, gap, stride, limit, _) = e
    bs, off = c
    jj = off // cc
    if jj >= kk or tuple(bs) != ((ent, 1),) + tuple((gap + stride * i, cc) for i in range(jj + 1)):
        return None
    return ('sub', c, ((((I.GB, 1),), off % cc), cc, ('num', 0), ('val', limit)))


def ghost(k, r):
    return r[0] == 'sub' and sub(k, r[1]) == r


def gl(k, np):
    """`CFun.gl` (`CoreMode.mlGl`): its caller's cells linked, `{d: (slot, k)}`, or None."""
    e = ml_k(k)
    return {d: (b, c) for d, b, c in e[1][5]} if e is not None else None

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

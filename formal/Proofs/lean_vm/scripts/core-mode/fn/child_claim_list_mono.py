"""`child_claim_list_mono`'s rules: its frame loops (`CoreMode.cmK`), their entries a frame. The guest specializes it on
an entry's cells: `child_claim_list_mono__L{cells}`."""
from fnrules import I, lean_def, guest_const, shapes
from sigseed import cell, num, ex, run, sig

# its specializations, each with its entries' cells
CELLS = {k: cc for k, (cc,) in shapes('child_claim_list_mono').items()}

# its reads of the last record, in a run made up from the frames' records (`der`)
FEATURES = {k: [{'der'}] for k in CELLS}

# its frame loops (`CoreMode.cmK`), as its Lean data says: their entries a frame, an entry's cells, the walk's entry,
# first gap, the gaps' stride and the caller's cells linked (`CoreMode.cmGl`)
CM_LOOPS = {e[0]: e[1:] for e in lean_def('child_claim_list_mono', 'Data', 'cmLoops')}


_ST, _MR = guest_const('KECCAK_STATE'), guest_const('MONO_REC')
_HT, _HL = '⟨0, 0, [((.hp 1 2), 1)]⟩', '(.ex (.hp 1 5) 0)'
# a walk record's cells read and written: the sponge's state, the coverage slot, the table entry
_REC = tuple(range(_ST + 2))


def _loop(cc):
    """A frame loop `(x, n, chain, base)`: record `x` at entry, the caller's table (its cell `2`, below its `limit`,
    its cell `5`, `cc` cells an entry) read, the next record written."""
    return sig(range(6), 6, [], pre=[cell(d, [(2, _MR), (4, 1)]) for d in _REC],
               preR=[run(_HT, num(0), _HL, cc, d) for d in range(cc)],
               term=['(%s, %s)' % (ex(2), ex(3))], postL=[run(cell(0, [(4, 1)]), ex(2), ex(3), _MR, _MR + d) for d in _REC])


# its walk and its loops (by their numbers, `claim_list_digest.LOOPS`)
CONTRACTS = {}
for _k, _cc in CELLS.items():
    _own = [run(cell(0, [(2, 1)]), num(0), ex(5), _cc, d) for d in range(_cc)]
    CONTRACTS[_k] = sig(range(9), None, [9, 10], preR=_own, postR=_own)
    CONTRACTS.update({_k + '_loop%d' % i: _loop(_cc) for i in range(2)})


def sub(k, c):
    """`CoreMode.cmSub`: a frame loop's read of entry `jj`'s cell `c`, the run of its caller's table (ghost `0`,
    stride the entry's cells, below the exponent of ghost `1`, its caller's `limit`), or None."""
    e = CM_LOOPS.get(I.callee(k))
    if e is None:
        return None
    m, cc, ent, gap, stride, _ = e
    bs, off = c
    jj = off // cc
    if jj >= m or tuple(bs) != ((ent, 1),) + tuple((gap + stride * i, cc) for i in range(jj + 1)):
        return None
    return ('sub', c, ((((I.GB, 1),), off % cc), cc, ('num', 0), ('val', I.GB + 1)))


def ghost(k, r):
    """`CoreMode.cmSub`: a read (`sub`), or ghost `1`'s exponent `0 < e(limit)`."""
    if I.callee(k) not in CM_LOOPS:
        return False
    return (r[0] == 'sub' and sub(k, r[1]) == r) or r == ('lt', ('num', 0), ('val', I.GB + 1))


def gl(k, np):
    """`CFun.gl` (`CoreMode.cmGl`, `loopGl`): its caller's cells its first ghost slots, the caller's frame address the
    next, `{d: (slot, 0)}`, or None."""
    e = CM_LOOPS.get(I.callee(k))
    if e is None:
        return None
    g = {d: (np + j, 0) for j, d in enumerate(e[5])}
    g[0] = (np + len(e[5]), 0)
    return g


# ---- its counts (`scripts/count`)

# counted by its tree's shape in the `V` family (`child_claim_list_digest`'s); its frame weight in `VsCountData`, where
# `child_claim_list_digest`'s rule file places it
COUNT_SHAPE = {k: 'V' for k in CELLS}
COUNT_OM = __import__('fnrules').rule('child_claim_list_digest').om('child_claim_list_mono')

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = [
    'LeanVM/Guest/CoreMode/Fam/MonoChain.lean',
]

"""`child_claim_list_mono`'s rules: its frame loops (`CoreMode.cmK`), their claims a frame."""
from fnrules import I, lean_def, guest_const
from sigseed import cell, num, ex, run, sig

# its reads of the last record, in a run made up from the frames' records (`der`)
FEATURES = {'child_claim_list_mono': [{'der'}]}

# a claim's cells, at the head of its slot; a slot's, the reads' stride (`CoreMode.slotStride`)
_CC, _SL = guest_const('CLAIM_CELLS'), guest_const('SLOT_CELLS')

# its frame loops (`CoreMode.cmK`), as its Lean data says: their claims a frame, entry, first gap, the gaps' stride and
# the caller's parameters linked
CM_LOOPS = {f: (w[1:], ds) for f, w, ds in lean_def('child_claim_list_mono', 'Data', 'cmLoops')}


_ST, _MR = guest_const('KECCAK_STATE'), guest_const('MONO_REC')
_HT, _HL = '⟨0, 0, [((.hp 1 2), 1)]⟩', '(.ex (.hp 1 4) 0)'
# the caller's table (its cell `2`), read in its first `limit` slots (its cell `4`)
_TABLE = [run(_HT, num(0), _HL, _SL, d) for d in range(_CC)]
# a walk record's cells read and written: the sponge's state, the walk's slot
_REC = tuple(range(_MR))


def _loop():
    """A frame loop `(x, n, chain, base)`: record `x` at entry, the caller's table read, the next record written."""
    return sig(range(6), 6, [], pre=[cell(d, [(2, _MR), (4, 1)]) for d in _REC], preR=_TABLE,
               term=['(%s, %s)' % (ex(2), ex(3))], postL=[run(cell(0, [(4, 1)]), ex(2), ex(3), _MR, _MR + d) for d in _REC])


_OWN = [run(cell(0, [(2, 1)]), num(0), ex(4), _SL, d) for d in range(_CC)]
# its walk and its loops (by their numbers, `claim_list_digest.LOOPS`)
CONTRACTS = {'child_claim_list_mono': sig(range(8), None, [8, 9], preR=_OWN, postR=_OWN)}
CONTRACTS.update({'child_claim_list_mono_loop%d' % i: _loop() for i in range(2)})


def sub(k, c):
    """`CoreMode.cmSub`: a frame loop's read `c` in claim `jj`'s slot, the run of its caller's table (ghost `0`,
    stride `SLOT_CELLS`, below the exponent of ghost `1`, its caller's `limit`), or None."""
    e = CM_LOOPS.get(I.callee(k))
    if e is None:
        return None
    m, slot, gap, stride = e[0]
    bs, off = c
    jj = off // _SL
    if jj >= m or tuple(bs) != ((slot, 1),) + tuple((gap + stride * i, 1) for i in range(jj + 1)):
        return None
    return ('sub', c, ((((I.GB, 1),), off % _SL), _SL, ('num', 0), ('val', I.GB + 1)))


def ghost(k, r):
    """`CoreMode.cmSub`: a read (`sub`), or ghost `1`'s exponent `0 < e(limit)`."""
    if I.callee(k) not in CM_LOOPS:
        return False
    return (r[0] == 'sub' and sub(k, r[1]) == r) or r == ('lt', ('num', 0), ('val', I.GB + 1))


def gl(k, np):
    """Its caller's cells its ghost slots, `{d: (slot, 0)}`, or None: parameter `p`'s cell is `2 + p`."""
    e = CM_LOOPS.get(I.callee(k))
    if e is None:
        return None
    return {2 + p: (np + j, 0) for j, p in enumerate(e[1])}


# ---- its counts (`scripts/count`)

# counted by its tree's shape in the `V` family (`child_claim_list_digest`'s); its frame weight in `VsCountData`
COUNT_SHAPE = {'child_claim_list_mono': 'V'}
COUNT_OM = {'child_claim_list_mono': ('VsCountData', 4)}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = [
    'LeanVM/Guest/CoreMode/Fam/MonoChain.lean',
]

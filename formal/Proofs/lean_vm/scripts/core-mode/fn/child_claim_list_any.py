"""`child_claim_list_any`'s rules: its contract and its loops', the ghost family `cm` at the slots its callees hint and
range check (`CoreMode.CmReads.idx`), the helpers of `child_claim_list_last`'s."""

from sigseed import cell, num, ex, run, sig
from fnrules import I, lean_def, guest_const

# a claim's cells, at the head of its slot; a slot's, the reads' stride (`CoreMode.slotStride`)
_CC, _SL, _ST = guest_const('CLAIM_CELLS'), guest_const('SLOT_CELLS'), guest_const('KECCAK_STATE')
_GROUP = guest_const('CLAIM_GROUP')
# the caller's table (its cell `2`), read in its first `limit` slots (its cell `4`)
_TABLE = [run('⟨0, 0, [((.hp 1 2), 1)]⟩', num(0), '(.ex (.hp 1 4) 0)', _SL, d) for d in range(_CC)]
# its own table, `limit` its cell `4`
_OWN = [run(cell(0, [(2, 1)]), num(0), ex(4), _SL, d) for d in range(_CC)]


def _loop():
    """A frame loop `(x, n, entries, base, last, chain)`: record `x`'s state at entry, the caller's table read, the next
    record's state written."""
    return sig(range(8), 8, [], pre=[cell(d, [(2, _ST), (7, 1)]) for d in range(_ST)], preR=_TABLE,
               term=['(%s, %s)' % (ex(2), ex(3))], postL=[run(cell(0, [(7, 1)]), ex(2), ex(3), _ST, _ST + d)
                                                         for d in range(_ST)])


def _last(k):
    """`child_claim_list_last__L{k}(state, entries, marks, last)`: the record's state, the caller's table read for `k`
    claims."""
    st = [run(cell(0, [(2, 1)]), num(0), num(_ST), 1, 0)]
    return sig(range(6), None, [6, 7], preR=st + (_TABLE if k else []), postR=st)


# its walk and its loops (by their numbers, `claim_list_digest.LOOPS`)
CONTRACTS = {'child_claim_list_any': sig(range(8), None, [8, 9], preR=_OWN, postR=_OWN)}
CONTRACTS.update({'child_claim_list_any_loop%d' % i: _loop() for i in range(2)})

# its callees reading its table (`CoreMode.cmK`), as its Lean data says: their table parameter, the offsets hinted, the
# caller's parameters linked
CM_LOOPS = {f: (w[1:], ds) for f, w, ds in lean_def('child_claim_list_any', 'Data', 'loops')}
_ENT, _O1, _O2, _OS = lean_def('child_claim_list_any', 'Data', 'lastShape')
CM_LOOPS.update({'child_claim_list_last__L%d' % (j + 1): ((_ENT, [_O1] + [_O2 + _OS * i for i in range(j)]), [0, 2])
                 for j in range(_GROUP - 1)})


def sub(k, c):
    """`CoreMode.cmSub`: a read `c` in the slot at a hinted offset, the run of its caller's table (ghost `0`, stride
    `SLOT_CELLS`, below the exponent of ghost `1`, its caller's `limit`), or None."""
    e = CM_LOOPS.get(k)
    if e is None:
        return None
    ent, offs = e[0]
    bs, off = c
    if off >= _SL or len(bs) != 2 or bs[0] != (ent, 1) or bs[1][1] != 1 or bs[1][0] not in offs:
        return None
    return ('sub', c, ((((I.GB, 1),), off), _SL, ('num', 0), ('val', I.GB + 1)))


def ghost(k, r):
    """`CoreMode.cmSub`: a read (`sub`), or ghost `1`'s exponent `0 < e(limit)`."""
    if k not in CM_LOOPS:
        return False
    return (r[0] == 'sub' and sub(k, r[1]) == r) or r == ('lt', ('num', 0), ('val', I.GB + 1))


def gl(k, np):
    """Its caller's cells its ghost slots, `{d: (slot, 0)}`, or None: parameter `p`'s cell is `2 + p`."""
    e = CM_LOOPS.get(k)
    if e is None:
        return None
    return {2 + p: (np + j, 0) for j, p in enumerate(e[1])}


# ---- its counts (`scripts/count`)

# counted by its tree's shape in the `V` family (`child_claim_list_digest`'s); its frame weight in `VsCountData`
COUNT_SHAPE = {'child_claim_list_any': 'V'}
COUNT_OM = {'child_claim_list_any': ('VsCountData', 3)}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = [
    'LeanVM/Guest/CoreMode/Fam/ResA.lean',
]

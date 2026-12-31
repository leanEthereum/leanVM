"""`child_claim_list_mono_last`'s rules: the ghost family `ml`."""
import re
from fnrules import I, lean_def, guest_const
from sigseed import cell, num, run, sig  # noqa: F401

# a claim's cells, at the head of its slot; a slot's, the reads' stride (`CoreMode.slotStride`)
_CC, _SL = guest_const('CLAIM_CELLS'), guest_const('SLOT_CELLS')

_ST, _GROUP = guest_const('KECCAK_STATE'), guest_const('CLAIM_GROUP')
# the caller's table (its cell `2`), read in its first `limit` slots (its cell `4`)
_TABLE = [run('⟨0, 0, [((.hp 1 2), 1)]⟩', num(0), '(.ex (.hp 1 4) 0)', _SL, d) for d in range(_CC)]


def _last(k):
    """`child_claim_list_mono_last__L{k}(rec, entries, mark, limit)`: the record's state and walk, the caller's table
    read for `k` claims."""
    st = [run(cell(0, [(2, 1)]), num(0), num(_ST + 1), 1, 0)]
    return sig(range(6), None, [6, 7], preR=st + (_TABLE if k else []), postR=st)


CONTRACTS = {'child_claim_list_mono_last__L%d' % k: _last(k) for k in range(_GROUP)}


# its reads' shape (`CoreMode.mlSub`) and its links, as its Lean data says: the walk's slot,
# first gap, the gaps' stride, the bound parameter, the caller's parameters linked `(p, slot, k)`
SLOT, GAP, STRIDE, LIMIT, GL = lean_def('child_claim_list_mono_last', 'Data', 'mlShape')


def ml_k(k):
    """`CoreMode.mlK`: `k` for `child_claim_list_mono_last__L{k}`, `1 ≤ k < 17`."""
    m = re.fullmatch(r'child_claim_list_mono_last__L(\d+)', k)
    return int(m.group(1)) if m and 1 <= int(m.group(1)) < 17 else None


def sub(k, c):
    """`CoreMode.mlSub`: its read `c` in claim `jj`'s slot, the run of its caller's table (its ghost, stride `SLOT_CELLS`,
    below the exponent of its parameter `limit`), or None."""
    kk = ml_k(k)
    bs, off = c
    jj = off // _SL
    if kk is None or jj >= kk or tuple(bs) != ((SLOT, 1),) + tuple((GAP + STRIDE * i, 1) for i in range(jj + 1)):
        return None
    return ('sub', c, ((((I.GB, 1),), off % _SL), _SL, ('num', 0), ('val', LIMIT)))


def ghost(k, r):
    return r[0] == 'sub' and sub(k, r[1]) == r


def gl(k, np):
    """Its caller's cells linked, `{d: (slot, k)}`, or None: parameter `p`'s cell is `2 + p`."""
    return {2 + p: (b, c) for p, b, c in GL} if ml_k(k) is not None else None

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

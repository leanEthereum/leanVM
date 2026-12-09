"""`child_claim_list_mono_last`'s rules: the ghost family `ml`."""
import re
from fnrules import I, lean_def, guest_const
from sigseed import cell, num, run, sig

# a claim's cells in the table, the reads' stride (`CoreMode.claimStride`)
_CC = guest_const('CLAIM_CELLS')

_TOK, _GROUP = guest_const('FS_TOKEN'), guest_const('CLAIM_GROUP')
# the caller's table (its cell `2`), read below its `limit` (its cell `5`)
_TABLE = [run('⟨0, 0, [((.hp 1 2), 1)]⟩', num(0), '(.ex (.hp 1 5) 0)', _CC, d) for d in range(_CC)]


def _last(k, f):
    """`child_claim_list_mono_last__L{k}_L{f}(rec, cov, ent, region, mark, limit)`: the record's token unless fresh,
    the caller's table read for `k` claims."""
    return sig(range(8), None, [8, 9], pre=[] if f else [cell(_TOK, [(2, 1)])], preR=_TABLE if k else [],
               postR=[] if f else [run(cell(0, [(2, 1)]), num(0), num(1), 1, _TOK)])


CONTRACTS = {'child_claim_list_mono_last__L%d_L%d' % (k, f): _last(k, f) for k in range(_GROUP) for f in range(2)}


# its reads' shape (`CoreMode.mlSub`) and its links (`CoreMode.mlGl`), as its Lean data says: entry, first gap, the
# gaps' stride, the bound parameter, the caller's cells linked `(d, slot, k)`
ENT, GAP, STRIDE, LIMIT, GL = lean_def('child_claim_list_mono_last', 'Data', 'mlShape')


def ml_k(k):
    """`CoreMode.mlK`: `k` for `child_claim_list_mono_last__L{k}_L{f}`, `1 ≤ k < 17`."""
    m = re.fullmatch(r'child_claim_list_mono_last__L(\d+)_L[01]', k)
    return int(m.group(1)) if m and 1 <= int(m.group(1)) < 17 else None


def sub(k, c):
    """`CoreMode.mlSub`: its read of claim `jj`'s entry `c`, the run of its caller's table (its ghost, stride `CLAIM_CELLS`, below
    the exponent of its parameter `limit`), or None."""
    kk = ml_k(k)
    bs, off = c
    jj = off // _CC
    if kk is None or jj >= kk or tuple(bs) != ((ENT, 1),) + tuple((GAP + STRIDE * i, _CC) for i in range(jj + 1)):
        return None
    return ('sub', c, ((((I.GB, 1),), off % _CC), _CC, ('num', 0), ('val', LIMIT)))


def ghost(k, r):
    return r[0] == 'sub' and sub(k, r[1]) == r


def gl(k, np):
    """`CFun.gl` (`CoreMode.mlGl`): its caller's cells linked, `{d: (slot, k)}`, or None."""
    return {d: (b, c) for d, b, c in GL} if ml_k(k) is not None else None

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

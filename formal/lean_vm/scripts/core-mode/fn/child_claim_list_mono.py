"""`child_claim_list_mono`'s rules: its frame loops (`CoreMode.cmK`), their claims a frame; its first frame's table
reads in range (`CoreMode.mgFam`)."""
import os
import re
from fnrules import I, lean_def, guest_const, OWNDIR
from sigseed import cell, num, ex, run, sig

# its reads of the last record, in a run made up from the frames' records (`der`)
FEATURES = {'child_claim_list_mono': [{'der'}]}

# a claim's cells in the table, the reads' stride (`CoreMode.claimStride`)
_CC = guest_const('CLAIM_CELLS')

# its frame loops (`CoreMode.cmK`), as its Lean data says: their claims a frame, entry, first gap, the gaps' stride and
# the caller's cells linked (`CoreMode.cmGl`)
CM_LOOPS = {e[0]: e[1:] for e in lean_def('child_claim_list_mono', 'Data', 'cmLoops')}


_ST, _TOK, _MR = guest_const('KECCAK_STATE'), guest_const('FS_TOKEN'), guest_const('MONO_REC')
_HT, _HL = '⟨0, 0, [((.hp 1 2), 1)]⟩', '(.ex (.hp 1 5) 0)'
# the caller's table (its cell `2`), read below its `limit` (its cell `5`)
_TABLE = [run(_HT, num(0), _HL, _CC, d) for d in range(_CC)]
# a walk record's cells read and written: the token, the coverage slot, the table entry
_REC = (_TOK, _ST, _ST + 1)


def _loop():
    """A frame loop `(x, n, chain, base)`: record `x` at entry, the caller's table read, the next record written."""
    return sig(range(6), 6, [], pre=[cell(d, [(2, _MR), (4, 1)]) for d in _REC], preR=_TABLE,
               term=['(%s, %s)' % (ex(2), ex(3))], postL=[run(cell(0, [(4, 1)]), ex(2), ex(3), _MR, _MR + d) for d in _REC])


_OWN = [run(cell(0, [(2, 1)]), num(0), ex(5), _CC, d) for d in range(_CC)]
# its walk and its loops (by their numbers, `claim_list_digest.LOOPS`)
CONTRACTS = {'child_claim_list_mono': sig(range(9), None, [9, 10], preR=_OWN, postR=_OWN)}
CONTRACTS.update({'child_claim_list_mono_loop%d' % i: _loop() for i in range(3)})


def sub(k, c):
    """`CoreMode.cmSub`: a frame loop's read of claim `jj`'s entry `c`, the run of its caller's table (ghost `0`,
    stride `CLAIM_CELLS`, below the exponent of ghost `1`, its caller's `limit`), or None."""
    e = CM_LOOPS.get(I.callee(k))
    if e is None:
        return None
    m, ent, gap, stride, _ = e
    bs, off = c
    jj = off // _CC
    if jj >= m or tuple(bs) != ((ent, 1),) + tuple((gap + stride * i, _CC) for i in range(jj + 1)):
        return None
    return ('sub', c, ((((I.GB, 1),), off % _CC), _CC, ('num', 0), ('val', I.GB + 1)))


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
    g = {d: (np + j, 0) for j, d in enumerate(e[4])}
    g[0] = (np + len(e[4]), 0)
    return g


# its first frame's walks (`CoreMode.mgWalks`): branch conditions, claims, first gap, the gaps' stride; and `limit_g`
MG_WALKS = [(tuple(tuple(c) for c in cs), m, g, s)
            for cs, m, g, s in lean_def('child_claim_list_mono', 'Fam', 'mgWalks')]
MG_LIMIT = lean_def('child_claim_list_mono', 'Fam', 'mgLimit')
# the family is registered (`fams` in its Fam.lean, with its soundness, `fnreg.py`)
MG_ON = bool(re.search(r'^(?:noncomputable )?def fams\b', open(
    os.path.join(OWNDIR, 'child_claim_list_mono', 'Fam.lean'), encoding='utf-8').read(), re.M))


def _mg_idx(gap, stride, jj):
    """`CoreMode.mgIdx`: offset `jj` of a walk over the gaps `gap + stride·i`, `i <= jj`."""
    return ('val', gap) if jj == 0 else ('mono', (tuple((gap + stride * i, 1) for i in range(jj + 1)), jj))


def fam(k, r):
    """`CoreMode.mgFam`: where a walk's conditions hold, its offset `jj` below its claims is below `e(limit_g)`."""
    if not MG_ON or k != 'child_claim_list_mono' or r[0] != 'under' or r[2][0] != 'lt' or r[2][2] != ('val', MG_LIMIT):
        return False
    a = r[2][1]
    jj = a[1][1] if a[0] == 'mono' else 0
    return any(all(c in r[1] for c in cs) and jj < m and a == _mg_idx(g, s, jj) for cs, m, g, s in MG_WALKS)


# ---- its counts (`scripts/count`)

# counted by its tree's shape in the `V` family (`child_claim_list_digest`'s); its frame weight in `VsCountData`
COUNT_SHAPE = {'child_claim_list_mono': 'V'}
COUNT_OM = {'child_claim_list_mono': ('VsCountData', 4)}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = [
    'LeanVM/Guest/CoreMode/Fam/MonoChain.lean',
]

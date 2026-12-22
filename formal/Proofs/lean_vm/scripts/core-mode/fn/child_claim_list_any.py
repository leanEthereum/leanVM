"""`child_claim_list_any`'s rules: its contract and its loops', the helper of `child_claim_list_last`'s; the callees
reading its entries table are linked to it (`anylink.py`, `Res.anyLinks`). The guest specializes it on an entry's cells:
`child_claim_list_any__L{cells}`, each an origin of its own link, and so its contracts are a function of `cells`."""

from sigseed import cell, num, ex, run, sig
from fnrules import guest_const, shapes

_ST = guest_const('KECCAK_STATE')
# its specializations, each with its entries' cells
CELLS = {k: cc for k, (cc,) in shapes('child_claim_list_any').items()}
# the caller's table (its cell `2`), read below its `limit` (its cell `5`)
_HT, _HL = '⟨0, 0, [((.hp 1 2), 1)]⟩', '(.ex (.hp 1 5) 0)'


def _table(cc):
    """The caller's table, `cc` cells an entry."""
    return [run(_HT, num(0), _HL, cc, d) for d in range(cc)]


def _own(o, hi, cc):
    """The table at parameter cell `o`, `[0, hi)`, `cc` cells an entry."""
    return [run(cell(0, [(o, 1)]), num(0), hi, cc, d) for d in range(cc)]


def _loop(cc):
    """A frame loop `(x, n, entries, region, base, last, chain)`: record `x`'s state at entry, the caller's table
    read, the next record's state written."""
    return sig(range(9), 9, [], pre=[cell(d, [(2, _ST), (8, 1)]) for d in range(_ST)], preR=_table(cc),
               term=['(%s, %s)' % (ex(2), ex(3))], postL=[run(cell(0, [(8, 1)]), ex(2), ex(3), _ST, _ST + d)
                                                         for d in range(_ST)])


def _last(k, cc):
    """`child_claim_list_last__L{k}_L{cc}(state, entries, region, marks, last)`: the record's state, the caller's table
    read for `k` entries."""
    st = [run(cell(0, [(2, 1)]), num(0), num(_ST), 1, 0)]
    return sig(range(7), None, [7, 8], preR=st + (_table(cc) if k else []), postR=st)


# its walk and its loops (by their numbers, `claim_list_digest.LOOPS`)
CONTRACTS = {}
for _k, _cc in CELLS.items():
    CONTRACTS[_k] = sig(range(9), None, [9, 10], preR=_own(2, ex(5), _cc), postR=_own(2, ex(5), _cc))
    CONTRACTS.update({_k + '_loop%d' % i: _loop(_cc) for i in range(2)})

# the callers the links start from, one an entry size (`anylink.py`)
ANY_ORIGIN = set(CELLS)
# its entries parameter and its bound parameter, `limit = w·g` (`Res.Link`'s `uE`, `uL`)
ANY_PARAMS = {k: ('entries_ptr', 'limit_g') for k in CELLS}


# ---- its counts (`scripts/count`)

# counted by its tree's shape in the `V` family (`child_claim_list_digest`'s); its frame weight in `VsCountData`, where
# `child_claim_list_digest`'s rule file places it
COUNT_SHAPE = {k: 'V' for k in CELLS}
COUNT_OM = __import__('fnrules').rule('child_claim_list_digest').om('child_claim_list_any')

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = [
    'LeanVM/Guest/CoreMode/Fam/ResA.lean',
    'LeanVM/Guest/CoreMode/Fam/LinkDefs.lean',
    'LeanVM/Guest/EndExecCoreLink.lean',
]

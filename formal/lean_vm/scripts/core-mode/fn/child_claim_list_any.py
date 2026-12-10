"""`child_claim_list_any`'s rules: its contract and its loops', the helper of `child_claim_list_last`'s; the callees
reading its entries table are linked to it (`anylink.py`, `Res.anyLink`)."""

from sigseed import cell, num, ex, run, sig
from fnrules import guest_const

_CC, _ST = guest_const('CLAIM_CELLS'), guest_const('KECCAK_STATE')
_GROUP = guest_const('CLAIM_GROUP')
# the caller's table (its cell `2`), read below its `limit` (its cell `5`), `CLAIM_CELLS` cells a claim
_HT, _HL = '⟨0, 0, [((.hp 1 2), 1)]⟩', '(.ex (.hp 1 5) 0)'
_TABLE = [run(_HT, num(0), _HL, _CC, d) for d in range(_CC)]


def _own(o, hi):
    """The table at parameter cell `o`, `[0, hi)`."""
    return [run(cell(0, [(o, 1)]), num(0), hi, _CC, d) for d in range(_CC)]


def _loop():
    """A frame loop `(x, n, chain, entries, region, base, last)`: record `x`'s state at entry, the caller's table
    read, the next record's state written."""
    return sig(range(9), 9, [], pre=[cell(d, [(2, _ST), (4, 1)]) for d in range(_ST)], preR=_TABLE,
               term=['(%s, %s)' % (ex(2), ex(3))], postL=[run(cell(0, [(4, 1)]), ex(2), ex(3), _ST, _ST + d)
                                                         for d in range(_ST)])


def _last(k, f):
    """`child_claim_list_last__L{k}_L{f}(state, entries, region, marks, last)`: the record's state unless fresh, the
    caller's table read for `k` claims."""
    return sig(range(7), None, [7, 8], preR=([] if f else [run(cell(0, [(2, 1)]), num(0), num(_ST), 1, 0)])
               + (_TABLE if k else []), postR=[] if f else [run(cell(0, [(2, 1)]), num(0), num(_ST), 1, 0)])


# its walk and its loops (by their numbers, `claim_list_digest.LOOPS`)
CONTRACTS = {'child_claim_list_any': sig(range(9), None, [9, 10], preR=_own(2, ex(5)), postR=_own(2, ex(5)))}
CONTRACTS.update({'child_claim_list_any_loop%d' % i: _loop() for i in range(3)})

ANY_ORIGIN = {'child_claim_list_any'}
# its entries parameter and its bound parameter, `limit = w·g` (`Res.Link`'s `uE`, `uL`)
ANY_PARAMS = {'child_claim_list_any': ('entries_ptr', 'limit_g')}


# ---- its counts (`scripts/count`)

# counted by its tree's shape in the `V` family (`child_claim_list_digest`'s); its frame weight in `VsCountData`
COUNT_SHAPE = {'child_claim_list_any': 'V'}
COUNT_OM = {'child_claim_list_any': ('VsCountData', 3)}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = [
    'LeanVM/Guest/CoreMode/Fam/ResA.lean',
    'LeanVM/Guest/CoreMode/Fam/LinkDefs.lean',
    'LeanVM/Guest/EndExecCoreLink.lean',
]

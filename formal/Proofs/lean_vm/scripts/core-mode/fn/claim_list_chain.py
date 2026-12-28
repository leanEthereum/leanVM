"""`claim_list_chain`'s rules: its contract and its loops' (the claims' cells written, `[0, n)` for `n_g = g^n`), the
helpers of its callees' (`claim_list_tail`, `claim_list_last`); its count by its tree's shape (`claim_list_digest`'s)."""
from sigseed import cell, num, ex, run, sig
from fnrules import guest_const

_CC, _SL, _ST = guest_const('CLAIM_CELLS'), guest_const('SLOT_CELLS'), guest_const('KECCAK_STATE')
_BIG, _GROUP = guest_const('CLAIM_BIG'), guest_const('CLAIM_GROUP')


def _claims(o, hi):
    """The claims at parameter cell `o`, `[0, hi)`, the first `CLAIM_CELLS` cells of a slot each."""
    return [run(cell(0, [(o, 1)]), num(0), hi, _SL, d) for d in range(_CC)]


def _loop(G):
    """A frame loop `(x, n, entries, chain)`, `G` claims a frame: record `x`'s state at entry, each frame's claims and
    the next record's state written."""
    return sig(range(6), 6, [], pre=[cell(d, [(2, _ST), (5, 1)]) for d in range(_ST)], term=['(%s, %s)' % (ex(2), ex(3))],
               postL=[run(cell(0, [(5, 1)]), ex(2), ex(3), _ST, _ST + d) for d in range(_ST)]
               + [run(cell(0, [(4, 1)]), ex(2), ex(3), _SL * G, _SL * j + d) for j in range(G) for d in range(_CC)])


def _last(k):
    """`claim_list_last__L{k}(state, slots)`: the record's state, `k` claims written in the slots from `slots`."""
    stR = [run(cell(0, [(2, 1)]), num(0), num(_ST), 1, 0)]
    return sig(range(4), None, [4, 5], preR=stR, postR=stR + (_claims(3, num(k)) if k else []))


def _tail():
    """`claim_list_tail(state, slots, rest)`: the record's state, the claims below `rest` written."""
    stR = [run(cell(0, [(2, 1)]), num(0), num(_ST), 1, 0)]
    return sig(range(5), None, [5, 6], preR=stR, postR=stR + _claims(3, ex(4)))


# the claims' cells written, `[0, n)` (`n_g = g^n`); the loops by their numbers (`claim_list_digest.LOOPS`)
CONTRACTS = {'claim_list_chain': sig(range(7), None, [7, 8], postR=_claims(2, ex(3))),
             'claim_list_chain_loop0': _loop(_BIG), 'claim_list_chain_loop1': _loop(_GROUP)}

# ---- its counts (`scripts/count`)

# counted by its tree's shape in the `V` family (`claim_list_digest`'s); its frame weight in `MvCountData`
COUNT_SHAPE = {'claim_list_chain': 'V'}
COUNT_OM = {'claim_list_chain': ('MvCountData', 3)}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

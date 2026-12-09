"""`claim_list_chain`'s rules: its contract and its loops' (the claims' cells written, `[0, n)` for `n_g = g^n`), the
helpers of its callees' (`claim_list_tail`, `claim_list_last`); its count by its tree's shape (`claim_list_digest`'s)."""
from sigseed import cell, num, ex, run, sig
from fnrules import guest_const

_CC, _ST = guest_const('CLAIM_CELLS'), guest_const('KECCAK_STATE')
_BIG, _GROUP = guest_const('CLAIM_BIG'), guest_const('CLAIM_GROUP')
# a record's token cell, `FS_TOKEN`
_TOK = guest_const('FS_TOKEN')


def _claims(o, hi):
    """The claims at parameter cell `o`, `[0, hi)`, `CLAIM_CELLS` cells each."""
    return [run(cell(0, [(o, 1)]), num(0), hi, _CC, d) for d in range(_CC)]


def _loop(G):
    """A frame loop `(x, n, chain, entries)`, `G` claims a frame: record `x`'s token at entry, each frame's claims and
    the next record's token written."""
    return sig(range(6), 6, [], pre=[cell(_TOK, [(2, _ST), (4, 1)])], term=['(%s, %s)' % (ex(2), ex(3))],
               postL=[run(cell(0, [(4, 1)]), ex(2), ex(3), _ST, _ST + _TOK)]
               + [run(cell(0, [(5, 1)]), ex(2), ex(3), _CC * G, d) for d in range(_CC * G)])


def _last(k, f):
    """`claim_list_last__L{k}_L{f}(state, blk)`: the record's token unless fresh, `k` claims written at `blk`."""
    st = [] if f else [cell(_TOK, [(2, 1)])]
    stR = [] if f else [run(cell(0, [(2, 1)]), num(0), num(1), 1, _TOK)]
    blk = [run(cell(0, [(3, 1)]), num(0), num(_CC * k), 1, 0)] + _claims(3, num(k)) if k else []
    return sig(range(4), None, [4, 5], pre=st, postR=stR + blk)


def _tail(f):
    """`claim_list_tail__L{f}(state, blk, rest)`: the record's token unless fresh, the claims below `rest` written."""
    stR = [] if f else [run(cell(0, [(2, 1)]), num(0), num(1), 1, _TOK)]
    return sig(range(5), None, [5, 6], preR=stR, postR=stR + _claims(3, ex(4)))


# the claims' cells written, `[0, n)` (`n_g = g^n`); the loops by their numbers (`claim_list_digest.LOOPS`)
CONTRACTS = {'claim_list_chain': sig(range(7), None, [7, 8], postR=_claims(2, ex(3))),
             'claim_list_chain_loop0': _loop(_GROUP), 'claim_list_chain_loop1': _loop(_BIG),
             'claim_list_chain_loop2': _loop(_GROUP)}

# ---- its counts (`scripts/count`)

# counted by its tree's shape in the `V` family (`claim_list_digest`'s); its frame weight in `MvCountData`
COUNT_SHAPE = {'claim_list_chain': 'V'}
COUNT_OM = {'claim_list_chain': ('MvCountData', 3)}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

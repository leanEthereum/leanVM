"""`claim_list_chain`'s rules: its contract and its loops' (the entries' cells written, `[0, n)` for `n_g = g^n`), the
helpers of its callees' (`claim_list_tail`, `claim_list_last`); its count by its tree's shape (`claim_list_digest`'s).
The guest specializes it on an entry's cells: `claim_list_chain__L{cells}`, and so its contracts are a function of
`cells`."""
from sigseed import cell, num, ex, run, sig
from fnrules import guest_const, shapes

_ST = guest_const('KECCAK_STATE')
_BIG, _GROUP = guest_const('CLAIM_BIG'), guest_const('CLAIM_GROUP')
# its specializations, each with its entries' cells
CELLS = {k: cc for k, (cc,) in shapes('claim_list_chain').items()}


def _claims(o, hi, cc):
    """The entries at parameter cell `o`, `[0, hi)`, `cc` cells each."""
    return [run(cell(0, [(o, 1)]), num(0), hi, cc, d) for d in range(cc)]


def _loop(G, cc):
    """A frame loop `(x, n, entries, chain)`, `G` entries a frame: record `x`'s state at entry, each frame's entries
    and the next record's state written."""
    return sig(range(6), 6, [], pre=[cell(d, [(2, _ST), (5, 1)]) for d in range(_ST)], term=['(%s, %s)' % (ex(2), ex(3))],
               postL=[run(cell(0, [(5, 1)]), ex(2), ex(3), _ST, _ST + d) for d in range(_ST)]
               + [run(cell(0, [(4, 1)]), ex(2), ex(3), cc * G, d) for d in range(cc * G)])


def _last(k, cc):
    """`claim_list_last__L{k}_L{cc}(state, blk)`: the record's state, `k` entries written at `blk`."""
    stR = [run(cell(0, [(2, 1)]), num(0), num(_ST), 1, 0)]
    blk = [run(cell(0, [(3, 1)]), num(0), num(cc * k), 1, 0)] + _claims(3, num(k), cc) if k else []
    return sig(range(4), None, [4, 5], preR=stR, postR=stR + blk)


def _tail(cc):
    """`claim_list_tail__L{cc}(state, blk, rest)`: the record's state, the entries below `rest` written."""
    stR = [run(cell(0, [(2, 1)]), num(0), num(_ST), 1, 0)]
    return sig(range(5), None, [5, 6], preR=stR, postR=stR + _claims(3, ex(4), cc))


# the entries' cells written, `[0, n)` (`n_g = g^n`); the loops by their numbers (`claim_list_digest.LOOPS`)
CONTRACTS = {}
for _k, _cc in CELLS.items():
    CONTRACTS[_k] = sig(range(7), None, [7, 8], postR=_claims(2, ex(3), _cc))
    CONTRACTS[_k + '_loop0'] = _loop(_BIG, _cc)
    CONTRACTS[_k + '_loop1'] = _loop(_GROUP, _cc)

# ---- its counts (`scripts/count`)

# the entry sizes compiled, the larger first: the order of `B1.Digest.listFnsAll`, which the count modules index by
SIZES = sorted(set(CELLS.values()), reverse=True)


def spec(f, cc, k=None):
    """The list function `f` compiled at `cc` cells an entry: `f__L{cc}`, or `f__L{k}_L{cc}` with `k` entries left."""
    return '%s__L%d' % (f, cc) if k is None else '%s__L%d_L%d' % (f, k, cc)


# counted by its tree's shape in the `V` family (`claim_list_digest`'s); its frame weight in `MvCountData`, after
# `claim_list_digest`'s at its size
COUNT_SHAPE = {k: 'V' for k in CELLS}
COUNT_OM = {spec('claim_list_chain', cc): ('MvCountData', 3 + 2 * i) for i, cc in enumerate(SIZES)}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

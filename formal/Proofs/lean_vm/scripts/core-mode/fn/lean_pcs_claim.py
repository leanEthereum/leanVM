"""`lean_pcs_claim`'s contracts (`sigc.py`): the function and its two loops."""
import fnrules
from sigseed import cell, ex, num, run, sig

LEAN_PCS_MIN_VARIABLES, LEAN_PCS_CLAIM_REC, LEAN_PCS_N_SIZES = (
    fnrules.guest_const(c) for c in ('LEAN_PCS_MIN_VARIABLES', 'LEAN_PCS_CLAIM_REC', 'LEAN_PCS_N_SIZES'))
_TERM = ['(%s, %s)' % (ex(2), ex(3))]


def _bytes(o):
    """`tabs[g^v] = v` for each byte `v`, read at hinted bytes' exponents (`byte_value`), `tabs` the parameter at `o`."""
    return run(cell(0, [(o, 1)]), num(0), num(fnrules.guest_const('BYTE_VALUES')), 1, 0)


def _each(o, k=0, stride=1):
    """The loop's cell `k` at parameter `o`, `stride` cells a step, from the counter to the bound."""
    return run(cell(k, [(o, 1)]), ex(2), ex(3), stride, 0)


CONTRACTS = {
    # `lean_pcs_claim(nsel, tabs, point, oodp, out)`, `n = log(nsel) + LEAN_PCS_MIN_VARIABLES`: `n`'s byte `tabs[g^n]`, the
    # counter bytes `tabs[g^b]`, `b < n`, and the byte table read; the record's cells written at `out`, the point's and
    # the out-of-domain point's `n` coordinates at `point` and `oodp`.
    'lean_pcs_claim': sig(range(7), None, [], pre=[cell(LEAN_PCS_MIN_VARIABLES, [(2, 1), (3, 1)])],
                     preR=[run(cell(0, [(3, 1)]), num(0), ex(2, LEAN_PCS_MIN_VARIABLES), 1, 0), _bytes(3)],
                     post=[cell(j, [(6, 1)]) for j in range(LEAN_PCS_CLAIM_REC)],
                     postR=[run(cell(0, [(o, 1)]), num(0), ex(2, LEAN_PCS_MIN_VARIABLES), 1, 0) for o in (4, 5)]),
    # `lean_pcs_claim_loop0(m, pairs_g, tabs, el, cells, carry)`: from `m` to `pairs_g`, the carry `carry[m]` and the byte
    # table read; the next carry, two elements and three cells written a step.
    'lean_pcs_claim_loop0': sig(range(8), 8, [], pre=[cell(0, [(2, 1), (7, 1)])], preR=[_bytes(4)], term=_TERM,
                           postL=[_each(7, 1)] + [_each(5, k, 2) for k in range(2)]
                           + [_each(6, k, 3) for k in range(2, 5)]),
    # `lean_pcs_claim_loop1(b, ng, point, el, oodp, tabs, c0, c1, c2, root_end)`: from `b` to `ng`, the element
    # `el[b·g]`, the counter byte `tabs[b]` and the byte table read; `point[b]` and `oodp[b]` written.
    # (the elements' run is its semantic precondition's, `SEM_XPRE`)
    'lean_pcs_claim_loop1': sig(range(12), 12, [], preR=[_each(7), _bytes(7)], term=_TERM,
                           postL=[_each(4), _each(6)]),
}

def _top(k):
    """The atoms of `lean_pcs_claim`'s block before its `match` on `nsel`."""
    body = fnrules.I.CORE[k][1]
    return [s[1] for s in body[:next(i for i, s in enumerate(body) if s[0] == 'match')] if s[0] == 'a']


def _size(k):
    """The value `ng = nsel·g^LEAN_PCS_MIN_VARIABLES`."""
    nsel = fnrules.I.CORE[k][0][0]
    pows = {a[1] for a in _top(k) if a[0] == 'const' and a[2] == (fnrules.I.gf_mulx(1, LEAN_PCS_MIN_VARIABLES), 0)}
    d, = (a[1] for a in _top(k) if a[0] == 'mul' and a[2] == nsel and a[3] in pows)
    return d


def arg_bound(k, x):
    """`e(ng) < e(N) + LEAN_PCS_MIN_VARIABLES`, `nsel` range checked below `g^N`, `N = LEAN_PCS_N_SIZES`."""
    return LEAN_PCS_N_SIZES + LEAN_PCS_MIN_VARIABLES if k == 'lean_pcs_claim' and x == _size(k) else None


def split(k):
    """`(x, n)`: the selector of its `match` on the claim's size and its arms."""
    if k != 'lean_pcs_claim':
        return None
    return next((s[1], len(s[2])) for s in fnrules.I.CORE[k][1] if s[0] == 'match')


def arm_root(k):
    """Each arm's witnesses are found on the path holding `arm nsel r`: the value's read is stated under it (`sub`)."""
    return k == 'lean_pcs_claim'


def _els(k):
    """`(el, pairs)`: the elements' buffer and the number of its pairs, the loop's arguments."""
    a, = (s[3] for s in fnrules.I.CORE[k][1] if s[0] == 'callIf' and s[2] == '__loop0_lean_pcs_claim')
    return a[3], a[1]


def _value(k):
    """The value's cell `el·ng·g`, `ng = nsel·g^LEAN_PCS_MIN_VARIABLES`."""
    el, nsel = _els(k)[0], fnrules.I.CORE[k][0][0]
    return (tuple(sorted(((el, 1), (nsel, 1)))), LEAN_PCS_MIN_VARIABLES + 1)


def sub(k, c):
    """The value's read for an even `n`, `el[n + 1]`: a cell among the second elements of the pairs the pairs' loop
    wrote, `el[2 j + 1]`, stated under the site's path (the parity's branch). An odd `n` does not read it."""
    if k != 'lean_pcs_claim' or c != _value(k):
        return None
    el, pairs = _els(k)
    return ('under', None, ('sub', c, ((((el, 1),), 1), 2, ('num', 0), ('val', pairs))))


def _parity(k):
    """The guard of the parity's `ite`, nonzero where the size is even: the last top-level `ite`'s."""
    return [s[1] for s in fnrules.I.CORE[k][1] if s[0] == 'ite'][-1]


def fam(k, r):
    """`CoreMode.Own.lean_pcs_claim.fams`: the value's read among the pairs' second elements, where the parity's guard is
    not `0` (an even size); the range checks' bounds on the size (`nsel`, `ng`, the loop's bound)."""
    if k != 'lean_pcs_claim':
        return False
    g, r = (r[1], r[2]) if r[0] == 'under' else ((), r)
    nsel = fnrules.I.CORE[k][0][0]
    if r[0] == 'sub':
        s = sub(k, r[1])
        return s is not None and s[2] == r and ('nonzero', _parity(k)) in g
    if r[0] != 'lt' or r[2][0] != 'num':
        return False
    a, n = r[1], r[2][1]
    return (a == ('val', nsel) and n == LEAN_PCS_N_SIZES) or (a == ('val', _size(k)) and n == arg_bound(k, _size(k))) or \
        (a == ('mono', (((nsel, 1),), LEAN_PCS_MIN_VARIABLES)) and LEAN_PCS_N_SIZES + LEAN_PCS_MIN_VARIABLES <= n < 2 ** 62)


# the points' loop reads `el[b·g]`, which the pairs' loop's two interleaved runs wrote: no static run of the caller
# holds them all, so they are its semantic precondition's (`CoreMode/Fn/lean_pcs_claim/`)
SEM_XPRE = {'lean_pcs_claim_loop1': ((), [((((3, 1),), 1), 1, (((0, 1),), 0), (((1, 1),), 0))])}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

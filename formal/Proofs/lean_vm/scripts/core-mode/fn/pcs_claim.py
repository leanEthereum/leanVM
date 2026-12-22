"""`pcs_claim`'s contracts (`sigc.py`): the function and its two loops."""
import fnrules
from sigseed import cell, ex, num, run, sig

PCS_MIN_VARIABLES, PCS_CLAIM_REC = (fnrules.guest_const(c) for c in ('PCS_MIN_VARIABLES', 'PCS_CLAIM_REC'))
_TERM = ['(%s, %s)' % (ex(2), ex(3))]


def _bytes(o):
    """`tabs[g^v] = v` for each byte `v`, read at hinted bytes' exponents (`byte_value`), `tabs` the parameter at `o`."""
    return run(cell(0, [(o, 1)]), num(0), num(fnrules.guest_const('BYTE_VALUES')), 1, 0)


def _each(o, k=0, stride=1):
    """The loop's cell `k` at parameter `o`, `stride` cells a step, from the counter to the bound."""
    return run(cell(k, [(o, 1)]), ex(2), ex(3), stride, 0)


CONTRACTS = {
    # `pcs_claim(nsel, tabs, point, oodp, out)`, `n = log(nsel) + PCS_MIN_VARIABLES`: `n`'s byte `tabs[g^n]`, the
    # counter bytes `tabs[g^b]`, `b < n`, and the byte table read; the record's cells written at `out`, the point's and
    # the out-of-domain point's `n` coordinates at `point` and `oodp`.
    'pcs_claim': sig(range(7), None, [], pre=[cell(PCS_MIN_VARIABLES, [(2, 1), (3, 1)])],
                     preR=[run(cell(0, [(3, 1)]), num(0), ex(2, PCS_MIN_VARIABLES), 1, 0), _bytes(3)],
                     post=[cell(j, [(6, 1)]) for j in range(PCS_CLAIM_REC)],
                     postR=[run(cell(0, [(o, 1)]), num(0), ex(2, PCS_MIN_VARIABLES), 1, 0) for o in (4, 5)]),
    # `pcs_claim_loop0(m, pairs_g, tabs, el, cells, carry)`: from `m` to `pairs_g`, the carry `carry[m]` and the byte
    # table read; the next carry, two elements and three cells written a step.
    'pcs_claim_loop0': sig(range(8), 8, [], pre=[cell(0, [(2, 1), (7, 1)])], preR=[_bytes(4)], term=_TERM,
                           postL=[_each(7, 1)] + [_each(5, k, 2) for k in range(2)]
                           + [_each(6, k, 3) for k in range(2, 5)]),
    # `pcs_claim_loop1(b, ng, point, el, oodp, tabs, c0, c1, c2, root_end)`: from `b` to `ng`, the element
    # `el[b·g]`, the counter byte `tabs[b]` and the byte table read; `point[b]` and `oodp[b]` written.
    'pcs_claim_loop1': sig(range(12), 12, [], preR=[_each(5, 1), _each(7), _bytes(7)], term=_TERM,
                           postL=[_each(4), _each(6)]),
}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

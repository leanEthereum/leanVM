"""`layer_rounds`'s contracts (`sigc.py`): `layer_rounds__L{n}(fs0, .., fs4, cursor, run, prev_point, point, tabs)` reads
`cursor[g^k]`, `k < W·n`, `W = 2 + [ROUND3_GRIND_BITS > 0]` a round (`g_1`, `g_2` and the grind's nonce), with a grind the
windows table `tabs`, and `prev_point[g^q]`, `q < n`, leaves `point[g^q]`, `q < n`, written, and returns its cursor
`cursor·g^(W·n)` (frame cell `17`)."""
from fnrules import guest_const
from sigseed import sig, cell, num, run

GRIND = guest_const('ROUND3_GRIND_BITS') > 0
W = 2 + (1 if GRIND else 0)
WIN = 2 ** guest_const('WIN_TAB_BITS')


def par(i, n):
    """Parameter `i`'s cells `[p]·g^k`, `k < n`."""
    return run(cell(0, [(2 + i, 1)]), num(0), num(n), 1, 0)


def contract(n):
    return sig(range(12), None, range(12, 19), preR=[par(5, W * n), par(7, n)] + ([par(9, WIN)] if GRIND else []),
               postR=[par(8, n)], retV=['(17, %s)' % cell(W * n, [(7, 1)])])


# specialized on `n`; `n = 0` reads and writes nothing
CONTRACTS = {'layer_rounds__L%d' % n: contract(n) for n in range(1, 64)}

OWN = []

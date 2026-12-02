"""`keccak_plain_rounds`' contracts (`sigc.py`): `keccak_plain_rounds__L{n}_L{k0}(fs0, .., fs4, p0, p1, cursor, value,
point, tabs)` reads `cursor[g^k]`, `k < W·n`, `W = 2 + [ROUND2_GRIND_BITS > 0]` a round (`c₀`, `c₂` and the grind's
nonce), with a grind the windows table `tabs[g^w]`, `w < 2^WIN_TAB_BITS`, leaves `point[g^i]`, `i < n`, written, and
returns its cursor `cursor·g^(W·n)` (frame cell `18`)."""
from fnrules import guest_const, shapes
from sigseed import sig, cell, num, run

GRIND = guest_const('ROUND2_GRIND_BITS') > 0
W = 2 + (1 if GRIND else 0)
WIN = 2 ** guest_const('WIN_TAB_BITS')
# frame cells of `cursor`, `point`, `tabs` (parameter `i` at `2 + i`)
CUR, PT, TABS = 9, 11, 12


def contract(n):
    reads = run(cell(0, [(CUR, 1)]), num(0), num(W * n), 1, 0)
    tabs = [run(cell(0, [(TABS, 1)]), num(0), num(WIN), 1, 0)] if GRIND else []
    return sig(range(13), None, range(13, 20), pre=[cell(k, [(CUR, 1)]) for k in range(W * n)], preR=tabs,
               post=[cell(i, [(PT, 1)]) for i in range(n)], postR=[reads],
               retV=['(18, %s)' % cell(W * n, [(CUR, 1)])])


CONTRACTS = {k: contract(s[0]) for k, s in shapes('keccak_plain_rounds').items()}

OWN = []

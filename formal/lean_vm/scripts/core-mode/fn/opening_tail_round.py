"""`opening_tail_round`'s contract (`sigc.py`): `opening_tail_round(fs0, .., fs4, cursor, claim, tabs)` reads
`cursor[g^k]`, `k < W`, `W = 2 + [ROUND2_GRIND_BITS > 0]` (`c₀`, `c₂` and the round's nonce), with a grind the windows
table `tabs[g^w]`, `w < 2^WIN_TAB_BITS`, and returns its cursor `cursor·g^W` (frame cell `15`)."""
from fnrules import guest_const
from sigseed import sig, cell, num, run

GRIND = guest_const('ROUND2_GRIND_BITS') > 0
W = 2 + (1 if GRIND else 0)
WIN = 2 ** guest_const('WIN_TAB_BITS')
# frame cells of `cursor` and `tabs` (parameter `i` at `2 + i`)
CUR, TABS = 7, 9

CONTRACTS = {'opening_tail_round': sig(
    range(10), None, range(10, 18), pre=[cell(k, [(CUR, 1)]) for k in range(W)],
    preR=[run(cell(0, [(TABS, 1)]), num(0), num(WIN), 1, 0)] if GRIND else [],
    post=[cell(k, [(CUR, 1)]) for k in range(W)], retV=['(15, %s)' % cell(W, [(CUR, 1)])])}

OWN = []

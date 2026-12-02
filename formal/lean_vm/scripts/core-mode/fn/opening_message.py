"""`opening_message`'s contracts (`sigc.py`) for the specializations without a written one (`contracts/*.lean`):
`opening_message__L{n}_L1(fs0, .., fs4, cursor, out)` reads `n` words and the grind's nonce past `cursor`, writes
`out[g^k]`, `k < n`, and returns its cursor `cursor·g^(n + 1)` (frame cell `16`): the written ones' shape
(`opening_message__L8_L1`'s)."""
from fnrules import unwritten_shapes
from sigseed import sig, cell, num, run

# frame cells of `cursor` and `out` (parameter `i` at `2 + i`)
CUR, OUT = 7, 8


def contract(n):
    return sig(range(9), None, range(9, 17), pre=[cell(k, [(CUR, 1)]) for k in range(n + 1)],
               postR=[run(cell(0, [(CUR, 1)]), num(0), num(n + 1), 1, 0), run(cell(0, [(OUT, 1)]), num(0), num(n), 1, 0)],
               retV=['(16, %s)' % cell(n + 1, [(CUR, 1)])])


CONTRACTS = {k: contract(s[0]) for k, s in unwritten_shapes('opening_message').items() if s[1] == 1}

OWN = []

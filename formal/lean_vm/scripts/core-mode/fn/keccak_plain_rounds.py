"""`keccak_plain_rounds`' rules: its two specializations' contracts."""
from sigseed import sig, cell, num, run

# `keccak_plain_rounds(fs0..fs4, cursor, value, point, tabs, n)`, `n = 4, 5`: parameter `i` is frame cell `2 + i`. It
# reads `2n` stream words at the cursor, writes the `n` challenges at `point`, and returns the capacity, the cursor `2n`
# words on (return cell `16`) and the claim.
CUR, POINT = 7, 9


def _plain(n):
    return sig(range(11), None, range(11, 18), pre=[cell(k, [(CUR, 1)]) for k in range(2 * n)],
               post=[cell(k, [(POINT, 1)]) for k in range(n)],
               postR=[run(cell(0, [(CUR, 1)]), num(0), num(2 * n), 1, 0)],
               retV=['(16, %s)' % cell(2 * n, [(CUR, 1)])])


CONTRACTS = {'keccak_plain_rounds__L%d' % n: _plain(n) for n in (4, 5)}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

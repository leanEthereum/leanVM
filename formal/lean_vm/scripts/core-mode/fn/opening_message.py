"""`opening_message`'s rules: its contracts (`CONTRACTS`), one per message length, and the sponge it carries
(`sigc.SPONGE`)."""
import fnrules
from sigseed import sig, cell, num, run

# the message lengths it is specialized at, each with a nonce
WORDS = {'opening_message__L4_L1': 4, 'opening_message__L8_L1': 8, 'opening_message__L16_L1': 16,
         'opening_message__L32_L1': 32}


def _message(n):
    """`opening_message(fs0, cursor, out)`, `n` words and a nonce: the `n + 1` stream words from the cursor read, the
    first `n` written to `out`; it returns the challenge, the proof-of-work lane, the sponge and the cursor `n + 1`
    words on."""
    return sig(
        range(5), None, [5, 6, 7, 8],
        pre=[cell(k, [(3, 1)]) for k in range(n + 1)],
        postR=[run(cell(0, [(3, 1)]), num(0), num(n + 1), 1, 0), run(cell(0, [(4, 1)]), num(0), num(n), 1, 0)],
        retV=['(8, %s)' % cell(n + 1, [(3, 1)])])


CONTRACTS = {k: _message(n) for k, n in WORDS.items()}

# a pointer to the sponge at entry (parameter 0), one to the next sponge returned (return 2)
SPONGE = {k: (0, 2) for k in fnrules.names('opening_message')}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

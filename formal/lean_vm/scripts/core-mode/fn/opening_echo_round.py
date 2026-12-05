"""`opening_echo_round`'s contract (`sigc.py`)."""
from sigseed import cell, lst

# `opening_echo_round(fs0 .. fs4, cursor, claim, tabs, first)`: the echo and the round's two scalars read at the cursor
# (cells `0 .. 2`), which stay written; the returned cursor (the sixth return, frame cell `16`) is `cursor·g^3`.
_READ = [cell(k, [(7, 1)]) for k in range(3)]
CONTRACTS = {'opening_echo_round': ', '.join(
    [lst(map(str, range(11))), 'none', lst(_READ), '[]', '[]', lst(map(str, range(11, 19))), lst(_READ)] + ['[]'] * 5 +
    ['[(16, %s)]' % cell(3, [(7, 1)]), '[]', '[]'])}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

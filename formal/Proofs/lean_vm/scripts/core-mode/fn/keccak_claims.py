"""`keccak_claims`' rules: its contract (`CONTRACTS`)."""
from sigseed import sig, cell
import fnrules

# the table's column evaluations it reads from its output words on, and the weights it writes: the output words', then
# the input words'
WORDS = fnrules.guest_const('KECCAK_OUT_WORDS') + fnrules.guest_const('KECCAK_IN_WORDS')

# `keccak_claims(r_word, words, weights)`: the words read; the weights written; it returns the input words' value and
# the output words'
CONTRACTS = {
    'keccak_claims': sig(3, 2, pre=[cell(k, [(4, 1)]) for k in range(WORDS)],
                         post=[cell(k, [(5, 1)]) for k in range(WORDS)]),
}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

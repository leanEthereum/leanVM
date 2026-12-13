"""`keccak_claims`' rules: its contract (`CONTRACTS`) and the sponge it carries (`sigc.SPONGE`)."""
from sigseed import sig, cell
import fnrules

# the table's column evaluations it reads from its output words on, and the weights it writes: the output words', then
# the input words'
WORDS = fnrules.guest_const('KECCAK_OUT_WORDS') + fnrules.guest_const('KECCAK_IN_WORDS')

# `keccak_claims(fs0, words, weights)`: the words read; the weights written; it returns the sponge, the input words'
# value and the output words'
CONTRACTS = {
    'keccak_claims': sig(range(5), None, [5, 6, 7], pre=[cell(k, [(3, 1)]) for k in range(WORDS)],
                         post=[cell(k, [(4, 1)]) for k in range(WORDS)]),
}
SPONGE = {k: (0, 0) for k in fnrules.names('keccak_claims')}

# its own Lean files beside its Functions proofs' `Functions/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

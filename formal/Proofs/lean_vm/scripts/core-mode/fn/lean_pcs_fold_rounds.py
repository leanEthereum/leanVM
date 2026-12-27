"""`lean_pcs_fold_rounds`' contracts (`sigc.py`): its specializations `lean_pcs_fold_rounds__L{nbits}` and their loops, the number
of rounds runtime (`rounds_g`, cell 7)."""
from sigseed import cell, num, ex, run, prun, lt, sig
import fnrules

# the sponge's cells a permutation keeps, past a pointer to it (`sigc.SPONGE_CELLS`)
_SP = range(8, fnrules.guest_const('KECCAK_STATE'))


def _words(nbits):
    """The stream words a round reads: the two coefficients, and the nonce where there is a grind."""
    return 2 if nbits == 0 else 3


def _stream(o, lo, hi, nbits):
    """The rounds `[lo, hi)`'s stream words from the cursor at frame cell `o`, a strand a word."""
    s = _words(nbits)
    return [run(cell(0, [(o, 1)]), lo, hi, s, t) for t in range(s)]


def _tabs(o, nbits):
    """The window table a grind reads, `tabs` at frame cell `o` (`grind_check`, its windows `WIN_TAB_BITS` wide at
    most)."""
    return [run(cell(0, [(o, 1)]), num(0), num(2 ** fnrules.guest_const('WIN_TAB_BITS')), 1, 0)] if nbits else []


# `lean_pcs_fold_rounds(fs0, cursor, claim, alphas, tabs, rounds_g)`: the rounds' stream words and the window table read,
# the challenges `alphas[0, rounds)` written; it returns the sponge, the cursor past the rounds and the claim.
def _main(nbits):
    return sig(range(8), None, [8, 9, 10], preR=_stream(3, num(0), ex(7), nbits) + _tabs(6, nbits),
               postR=[run(cell(0, [(5, 1)]), num(0), ex(7), 1, 0)],
               retV=['(9, %s)' % cell(0, [(3, 1), (7, _words(nbits))])])


# its loop (`xr, rounds_g, chain, cursor, tabs, alphas`): row `xr` of `chain` (a pointer to a sponge, a claim) read with
# the sponge's cells past the pointer, the next row written with its sponge's, the round's challenge written.
def _loop(nbits):
    row = run(cell(0, [(2, 2), (4, 1)]), num(0), num(1), 1, 0)
    nxt = run(cell(0, [(4, 1)]), ex(2), ex(3), 2, 2)
    claim = run(cell(0, [(4, 1)]), ex(2), ex(3), 2, 3)
    return sig(range(8), 8, [], pre=[cell(k, [(2, 2), (4, 1)]) for k in (0, 1)],
               preR=_stream(5, ex(2), ex(3), nbits) + _tabs(6, nbits) + [row],
               term=[lt(ex(2), ex(3))], preP=[prun(row, _SP)],
               postL=[nxt, claim, run(cell(0, [(7, 1)]), ex(2), ex(3), 1, 0)], postLP=[prun(nxt, _SP)])


CONTRACTS = {}
for _k, (_b,) in fnrules.shapes('lean_pcs_fold_rounds').items():
    CONTRACTS[_k] = _main(_b)
    CONTRACTS[_k + '_loop0'] = _loop(_b)

# a pointer to the sponge at entry (parameter 0), one to the last round's sponge returned (return 0) (`sigc.SPONGE`)
SPONGE = {k: (0, 0) for k in fnrules.names('lean_pcs_fold_rounds')}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []


# its exponent facts (`Res.expFacts`, `ExpOk`): its number of rounds' exponent, carried down from its callers (its
# `expCarry`, `CoreMode.carryExpB`)
EXP_FACTS = fnrules.lean_def('lean_pcs_fold_rounds', 'Data', 'expFacts')

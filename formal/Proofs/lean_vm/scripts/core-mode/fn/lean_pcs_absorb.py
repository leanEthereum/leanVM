"""`lean_pcs_absorb`'s contracts (`sigc.py`): the function and its loop over the pairs of blocks."""
import fnrules
from sigseed import cell, ex, lt, num, run, sig

STATE = fnrules.guest_const('KECCAK_STATE')
# the cells of two blocks
PAIR = 17

CONTRACTS = {
    # `lean_pcs_absorb(msg, pairs_g)`: the cells of the `log(pairs_g)` pairs read at `msg`; the record of the state after
    # them written at the pointer frame cell `4` returns; frame cell `5` returns the cells after the pairs.
    'lean_pcs_absorb': sig(range(4), None, [4, 5],
                      preR=[run(cell(j, [(2, 1)]), num(0), ex(3), PAIR, 0) for j in range(PAIR)],
                      post=[cell(j, [(4, 1)]) for j in range(STATE)],
                      retV=['(5, %s)' % cell(0, [(2, 1), (3, PAIR)])]),
    # its loop (`xq, pairs_g, msg, chain`): the record at `chain·xq^STATE` read at entry, each pair's cells read at
    # `msg·xq^PAIR`, each iteration's next record written.
    'lean_pcs_absorb_loop0': sig(range(6), 6, [],
                            pre=[cell(j, [(2, STATE), (5, 1)]) for j in range(STATE)],
                            preR=[run(cell(j, [(4, 1)]), ex(2), ex(3), PAIR, 0) for j in range(PAIR)],
                            term=[lt(ex(2), ex(3))],
                            postL=[run(cell(STATE + j, [(5, 1)]), ex(2), ex(3), STATE, 0) for j in range(STATE)]),
}

# its loop's end `pairs_g` may be `g^0` (`scripts/count/checker.py`): a statement of at most five claims hashes no pair,
# and `lean_pcs_statement` computes the count it passes `lean_pcs_shake`, so no caller passes the constant
EMPTY_ENDS = {'lean_pcs_absorb': [1]}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

# its exponent fact (`Res.expFacts`, `ExpOk`): the number of pairs, which its range check bounds
EXP_FACTS = fnrules.lean_def('lean_pcs_absorb', 'Data', 'expFacts')

"""`lean_pcs_absorb`'s contracts (`sigc.py`): the function and its loop over the pairs of blocks."""
import fnrules
from sigseed import cell, ex, lt, num, run, sig

STATE = fnrules.guest_const('KECCAK_STATE')
# the cells of two blocks
PAIR = 17

CONTRACTS = {
    # `lean_pcs_absorb(msg, pairs_g)`: the cells of the `log(pairs_g)` pairs read at `msg`; the record of the state after
    # them written at the pointer frame cell `5` returns; frame cell `6` returns the cells after the pairs.
    'lean_pcs_absorb': sig(2, 2,
                      preR=[run(cell(j, [(3, 1)]), num(0), ex(4), PAIR, 0) for j in range(PAIR)],
                      post=[cell(j, [(5, 1)]) for j in range(STATE)],
                      retV=['(6, %s)' % cell(0, [(3, 1), (4, PAIR)])]),
    # its loop (`xq, pairs_g, msg, chain`): the record at `chain·xq^STATE` read at entry, each pair's cells read at
    # `msg·xq^PAIR`, each iteration's next record written.
    'lean_pcs_absorb_loop0': sig(4, 0,
                            pre=[cell(j, [(3, STATE), (6, 1)]) for j in range(STATE)],
                            preR=[run(cell(j, [(5, 1)]), ex(3), ex(4), PAIR, 0) for j in range(PAIR)],
                            term=[lt(ex(3), ex(4))],
                            postL=[run(cell(STATE + j, [(6, 1)]), ex(3), ex(4), STATE, 0) for j in range(STATE)]),
}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

# its exponent fact (`Res.expFacts`, `ExpOk`): the number of pairs, which its range check bounds
EXP_FACTS = fnrules.lean_def('lean_pcs_absorb', 'Data', 'expFacts')

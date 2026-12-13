"""`level_positions`' contracts (`sigc.py`): its specializations `level_positions__L{depth}_L{cap_depth}` and their
loops, the squeezes runtime (`squeezes_g`, cell 6), the later squeezes' records in strands up to its exponent."""

from sigseed import cell, num, ex, run, prun, lt, sig
import fnrules
_W = fnrules.rule('decode_query_windows')
per_word, tab_runs, records = _W.per_word, _W.tab_runs, _W.records


# `level_positions(word0, fs0, queries, tabs, squeezes_g)`: the first word's records, then each later squeeze's, a
# residue of the records a strand from squeeze `1` to `squeezes_g`'s exponent.
def _main(depth, cap):
    pw = per_word(depth)
    r0, p0 = records(depth, cap, 4, num(0), num(pw), 1, [0])
    rs, ps = records(depth, cap, 4, num(1), ex(6), pw, range(pw))
    return sig(range(7), None, range(7, 8), preR=tab_runs(depth, cap, 5), postR=r0 + rs, postP=p0 + ps)


# the sponge's cells a permutation keeps, past a pointer to it (`sigc.SPONGE_CELLS`)
_SP = range(8, fnrules.guest_const('KECCAK_STATE'))


# its squeezes' loop (`xs, squeezes_g, sqz, queries, tabs`): row `xs` of `sqz` (a pointer to a sponge) read with the
# sponge's cells past it, the next one written with its sponge's, the squeeze's records written.
def _loop(depth, cap):
    pw = per_word(depth)
    rs, ps = records(depth, cap, 5, ex(2), ex(3), pw, range(pw))
    row = run(cell(0, [(2, 1), (4, 1)]), num(0), num(1), 1, 0)
    nxt = run(cell(0, [(4, 1)]), ex(2), ex(3), 1, 1)
    return sig(range(7), 7, [], pre=[cell(0, [(2, 1), (4, 1)])], preR=tab_runs(depth, cap, 6) + [row],
               term=[lt(ex(2), ex(3))], preP=[prun(row, _SP)],
               postL=[nxt] + rs, postLP=[prun(nxt, _SP)] + ps)


CONTRACTS = {}
for _k, _s in fnrules.shapes('level_positions').items():
    CONTRACTS[_k] = _main(*_s)
    CONTRACTS[_k + '_loop0'] = _loop(*_s)

# a pointer to the sponge at entry (parameter 1), one to the last squeeze's sponge returned (return 0)
# (`sigc.SPONGE`)
SPONGE = {k: (1, 0) for k in fnrules.names('level_positions')}

# its own Lean files beside its function-level proofs' `Functions/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []


# its exponent facts (`Res.expFacts`, `ExpOk`): its runtime counts' exponents, carried down from its callers (its
# `expCarry`, `CoreMode.carryExpB`)
import fnrules as _R
EXP_FACTS = _R.lean_def('level_positions', 'Data', 'expFacts')


def fam(k, r):
    """`e(squeezes_g) > 1` (`CoreMode.Own.level_positions.fams`, carried down with its lower bound `2`): its loop writes
    the rows from `2`."""
    import fnrules, infer
    p = fnrules.param('level_positions', 'squeezes_g')
    return k in _R.lean_def('level_positions', 'Data', 'fns') and r == ('lt', ('num', 1), ('val', p)) and \
        infer.CORE[k][0][p:p + 1] == [p]

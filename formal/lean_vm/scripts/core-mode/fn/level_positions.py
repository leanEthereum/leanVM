"""`level_positions`' contracts (`sigc.py`): its specializations `level_positions__L{depth}_L{cap_depth}` and their
loops, the squeezes runtime (`squeezes_g`, cell 10), the later squeezes' records in strands up to its exponent."""

from sigseed import cell, num, ex, run, prun, lt, sig
import fnrules
_W = fnrules.rule('decode_query_windows')
per_word, tab_runs, records = _W.per_word, _W.tab_runs, _W.records
FS = fnrules.guest_const('FS_CELLS')


# `level_positions(word0, fs0 .. fs4, queries, tabs, squeezes_g)`: the first word's records, then each later
# squeeze's, a residue of the records a strand from squeeze `1` to `squeezes_g`'s exponent.
def _main(depth, cap):
    pw = per_word(depth)
    r0, p0 = records(depth, cap, 8, num(0), num(pw), 1, [0])
    rs, ps = records(depth, cap, 8, num(1), ex(10), pw, range(pw))
    return sig(range(11), None, range(11, 16), preR=tab_runs(depth, cap, 9), postR=r0 + rs, postP=p0 + ps)


# its squeezes' loop (`xs, squeezes_g, sqz, queries, tabs`): row `xs` of `sqz` read, the next one written, the
# squeeze's records written.
def _loop(depth, cap):
    pw = per_word(depth)
    rs, ps = records(depth, cap, 5, ex(2), ex(3), pw, range(pw))
    return sig(range(7), 7, [], pre=[cell(t, [(2, FS), (4, 1)]) for t in range(FS)], preR=tab_runs(depth, cap, 6),
               term=[lt(ex(2), ex(3))],
               postL=[run(cell(0, [(4, 1)]), ex(2), ex(3), FS, FS + t) for t in range(FS)] + rs, postLP=ps)


CONTRACTS = {}
for _k, _s in fnrules.shapes('level_positions').items():
    CONTRACTS[_k] = _main(*_s)
    CONTRACTS[_k + '_loop0'] = _loop(*_s)

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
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

"""`level_residual_sum`'s contracts (`sigc.py`): its specializations `level_residual_sum__L{prefix}_L{yr}_L{vanish}`
and their loops, the query counts runtime (`batches_g`, `rest_g`, cells 6, 7), walked as `level_residual` walks them."""
from sigseed import sig, cell, num, ex, run
import fnrules


def _chal(p, y, f, t):
    """The challenges `fold_cs·g^i`, `i < prefix`, at cell `f`, and `tail_cs·g^j`, `j < yr`, at cell `t`."""
    return [cell(i, [(f, 1)]) for i in range(p)] + [cell(j, [(t, 1)]) for j in range(y)]


# `level_residual_sum(positions, fold_cs, tail_cs, lam, batches_g, rest_g)`: the challenges and the positions
# `[0, RES_BATCH b + r)` read, the batches' strands up to `batches_g`'s exponent, the rest's from `positions·batches_g^8`.
def _sum(p, y):
    return sig(range(8), None, [8], pre=_chal(p, y, 3, 4),
               preR=[run(cell(0, [(2, 1)]), num(0), ex(6), 8, d) for d in range(8)] +
               [run(cell(0, [(2, 1), (6, 8)]), num(0), ex(7), 1, 0)])


# its batches' loop (`xr, g^b, positions, st, fold_cs, tail_cs, lam`): `st·xr^2` read at `0, 1`, written at `2, 3`,
# `positions·xr^8·g^d`, `d < 8`, read.
def _loop0(p, y):
    return sig(range(9), 9, [], pre=[cell(k, [(2, 2), (5, 1)]) for k in (0, 1)] + _chal(p, y, 6, 7),
               preR=[run(cell(0, [(4, 1)]), ex(2), ex(3), 8, d) for d in range(8)],
               term=['(%s, %s)' % (ex(2), ex(3))],
               postL=[run(cell(0, [(5, 1)]), ex(2), ex(3), 2, d) for d in (2, 3)])


# its rest's loop (`xq, g^r, rest, tail, fold_cs, tail_cs, lam`): `rest·xq^2` read at `0, 1`, written at `2, 3`,
# `tail·xq` read.
def _loop1(p, y):
    return sig(range(9), 9, [], pre=[cell(k, [(2, 2), (4, 1)]) for k in (0, 1)] + _chal(p, y, 6, 7),
               preR=[run(cell(0, [(5, 1)]), ex(2), ex(3), 1, 0)],
               term=['(%s, %s)' % (ex(2), ex(3))],
               postL=[run(cell(0, [(4, 1)]), ex(2), ex(3), 2, d) for d in (2, 3)])


CONTRACTS = {}
for _k, (_p, _y, _) in fnrules.shapes('level_residual_sum').items():
    CONTRACTS[_k] = _sum(_p, _y)
    CONTRACTS[_k + '_loop0'] = _loop0(_p, _y)
    CONTRACTS[_k + '_loop1'] = _loop1(_p, _y)

# its own Lean files beside its function-level proofs' `Functions/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []


# its exponent facts (`Res.expFacts`, `ExpOk`): its runtime counts' exponents, carried down from `level_residual_slow`
# (its `expCarry`, `CoreMode.carryExpB`)
import fnrules as _R
EXP_FACTS = _R.lean_def('level_residual_sum', 'Data', 'expFacts')

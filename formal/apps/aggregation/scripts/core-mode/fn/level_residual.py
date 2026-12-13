"""`level_residual`'s contracts (`sigc.py`): its specializations `level_residual__L{n_cols}_L{n_hs}_L{hs_bits}` and
their loops, the query counts runtime (`batches_g`, `rest_g`, cells 6, 7)."""
from sigseed import cell, num, ex, run, lt, sig
import fnrules
B, Q_FOLD = fnrules.guest_const('RES_BATCH'), fnrules.guest_const('Q_FOLD')


def _row(n_cols, n_hs, d, h):
    """The row's coordinates `row_d·g^t`, `t < n_cols`, at cell `d`, and the normalizers `hs·g^j`, `j < n_hs`, at `h`."""
    return [cell(t, [(d, 1)]) for t in range(n_cols)] + [cell(j, [(h, 1)]) for j in range(n_hs)]


def _queries(bs, lo, hi, S, ds):
    """The queries' positions and folds read at the product `bs`, over the runs `(lo, hi, S, d)`, `d ∈ ds`."""
    return [run(cell(k, bs), lo, hi, S, d) for d in ds for k in (0, Q_FOLD)]


# `level_residual(queries, row_d, hs, lam_inv, batches_g, rest_g)`: the row and the queries `[0, RES_BATCH b + r)`
# read, the batches' strands up to `batches_g`'s exponent, the rest's from `queries·batches_g^RES_BATCH`.
def _main(n_cols, n_hs):
    return sig(range(8), None, [8, 9], pre=_row(n_cols, n_hs, 3, 4),
               preR=_queries([(2, 1)], num(0), ex(6), B, range(B)) + _queries([(2, 1), (6, B)], num(0), ex(7), 1, [0]))


# its batches' loop (`xr, g^b, queries, chain, row_d, hs, lam_inv`): `chain·xr^2` read at `0, 1`, written at `2, 3`,
# the batch's queries read.
def _loop0(n_cols, n_hs):
    return sig(range(9), 9, [], pre=[cell(k, [(2, 2), (5, 1)]) for k in (0, 1)] + _row(n_cols, n_hs, 6, 7),
               preR=_queries([(4, 1)], ex(2), ex(3), B, range(B)), term=[lt(ex(2), ex(3))],
               postL=[run(cell(0, [(5, 1)]), ex(2), ex(3), 2, d) for d in (2, 3)])


# its rest's loop (`xq, g^r, rest, tail, row_d, hs, lam_inv`): `rest·xq^2` read at `0, 1`, written at `2, 3`, the
# query `tail·xq` read.
def _loop1(n_cols, n_hs):
    return sig(range(9), 9, [], pre=[cell(k, [(2, 2), (4, 1)]) for k in (0, 1)] + _row(n_cols, n_hs, 6, 7),
               preR=_queries([(5, 1)], ex(2), ex(3), 1, [0]), term=[lt(ex(2), ex(3))],
               postL=[run(cell(0, [(4, 1)]), ex(2), ex(3), 2, d) for d in (2, 3)])


CONTRACTS = {}
for _k, (_c, _h, _) in fnrules.shapes('level_residual').items():
    CONTRACTS[_k] = _main(_c, _h)
    CONTRACTS[_k + '_loop0'] = _loop0(_c, _h)
    CONTRACTS[_k + '_loop1'] = _loop1(_c, _h)

# its own Lean files beside its function-level proofs' `Functions/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []


# its exponent facts (`Res.expFacts`, `ExpOk`): its runtime counts' exponents, carried down from its callers (its
# `expCarry`, `CoreMode.carryExpB`)
import fnrules as _R
EXP_FACTS = _R.lean_def('level_residual', 'Data', 'expFacts')

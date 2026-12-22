"""`pcs_shape`'s contracts (`sigc.py`): its specializations `pcs_shape__L{i}`, each writing the shape record of the
opening of `2^(PCS_MIN_VARIABLES + i)` words; and the rows family of the functions that read that record
(`row_fam`, the mirror of `CoreMode/Fn/pcs_shape/RowDefs.lean`'s `rowFam` over `RowData.lean`'s `rows`)."""
from sigseed import sig, cell
import fnrules

_C = fnrules.guest_const


def _cells(i):
    """The record's cells `pcs_shape__L{i}` writes, as offsets from `shape`: the head, then each level's fields, the
    variables it leaves but for the final level."""
    levels = fnrules.guest_arr('PCS_LEVELS')[i]
    out = [_C('SH_MID'), _C('SH_YR'), _C('SH_REST')]
    for l in range(levels):
        at = _C('PCS_HEAD') + _C('PCS_LS') * l
        out += [at + _C(f) for f in ('LS_Q', 'LS_QB', 'LS_QR', 'LS_SQZ', 'LS_GRIND', 'LS_PAIR', 'LS_W', 'LS_CAP')]
        if l + 1 != levels:
            out += [at + _C('LS_MUSEL'), at + _C('LS_MU')]
    return sorted(out)


# `pcs_shape(shape)`: the record's cells written, constants; it returns one word.
CONTRACTS = {k: sig(range(3), None, [3], post=[cell(o, [(2, 1)]) for o in _cells(i)])
             for k, (i,) in fnrules.shapes('pcs_shape').items()}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

# ---- the rows family (`CoreMode.Own.pcs_shape.rowFam`) ----

CAP = 2 ** 62


def _tab(name):
    return fnrules.guest_arr(name)


def _at(a, i):
    return a[i] if i < len(a) else 0


def _sub(a, b):
    return a - b if a >= b else 0


def levels_of(n):
    """`levelsOf`."""
    return _at(_tab('PCS_LEVELS'), _sub(n, _C('PCS_MIN_VARIABLES')))


def row_fields(n, l):
    """`rowFields`: the fields of row `(n, l)`, by code."""
    s = _sub(n, _C('PCS_MIN_VARIABLES'))
    r = s * _C('PCS_MAX_LEVELS') + l
    q, sqz, w = _at(_tab('PCS_Q'), r), _at(_tab('PCS_SQZ'), r), _at(_tab('PCS_W'), r)
    mu, capd, pair = _at(_tab('PCS_MU'), r), _at(_tab('PCS_CAPD'), r), _at(_tab('PCS_PAIR'), r)
    yr, B = _at(_tab('PCS_YR'), s), _C('RES_BATCH')
    return [q, q // B if B else 0, q % B if B else q, _sub(sqz, 2), sqz, _at(_tab('PCS_GRIND'), r), pair, _sub(w, 1),
            w, _sub(mu, _C('PCS_MU_MIN')), mu, _sub(capd, _C('PCS_CAP_MIN')), 2 ** capd, _sub(levels_of(n), 2),
            _sub(levels_of(n), 1), _sub(yr, 1), _sub(n, _C('PCS_FOLD_0')), s, l, _at(_tab('PCS_PAIR_DEPTH'), pair),
            capd, n, levels_of(n), yr]


def rows_of(kind):
    """`rowsOf`: the rows of a kind."""
    out = []
    for n in range(_C('PCS_MIN_VARIABLES'), _C('PCS_MAX_VARIABLES') + 1):
        L = levels_of(n)
        ls = [[0], list(range(L)), list(range(_sub(L, 1))), [_sub(L, 1)], [0], list(range(1, 1 + _sub(L, 2))),
              list(range(1, 1 + _sub(L, 1)))]
        out += [(n, l) for l in (ls[kind] if kind < len(ls) else [])]
    return out


def _env_get(env, v):
    for a, e in env:
        if a == v:
            return e
    return None


def _split(env, bases):
    """`splitB`: the listed bases' exponent, and the other bases in order."""
    x, rest = 0, []
    for b, e in bases:
        g = _env_get(env, b)
        if g is None:
            rest.append((b, e))
        else:
            x += g * e
    return x, tuple(rest)


def _exp_c(env, c):
    return _split(env, c[0])[0] + c[1]


def _rest_c(env, c):
    return _split(env, c[0])[1]


def _exp_i(env, i):
    """`expI`."""
    if i[0] == 'num':
        return i[1]
    if i[0] == 'val':
        return _env_get(env, i[1])
    return _exp_c(env, i[1]) if not _rest_c(env, i[1]) else None


def _step(env, c, b, S):
    """`stepOf`."""
    ec, eb = _exp_c(env, c), _exp_c(env, b)
    if tuple(map(tuple, _rest_c(env, c))) == tuple(map(tuple, _rest_c(env, b))) and eb <= ec and 0 < S and \
            (ec - eb) % S == 0:
        return (ec - eb) // S
    return None


def eval_res(env, r):
    """`evalRes`: the residual `r` at the exponents `env`."""
    k = r[0]
    if k == 'lt':
        x, y = _exp_i(env, r[1]), _exp_i(env, r[2])
        return x is not None and y is not None and x < y < CAP
    if k == 'sub':
        c, (base, S, lo, hi) = r[1], r[2]
        j, lo, hi = _step(env, c, base, S), _exp_i(env, lo), _exp_i(env, hi)
        return j is not None and lo is not None and hi is not None and lo <= j < hi < CAP
    if k == 'subR':
        (qb, qs, qlo, qhi), (rb, rs, rlo, rhi) = r[1], r[2]
        if qs != rs:
            return False
        t = _step(env, qb, rb, rs)
        ql, qh, rl, rh = (_exp_i(env, i) for i in (qlo, qhi, rlo, rhi))
        return None not in (t, ql, qh, rl, rh) and rl <= ql + t and qh + t <= rh and max(ql, qh, rl, rh) < CAP
    if k == 'under':
        def no(c):
            e = _env_get(env, c[1]) if c[0] == 'arm' else None
            return e is not None and e != c[2] and e < CAP and c[2] < CAP
        return any(no(c) for c in r[1]) or eval_res(env, r[2])
    if k == 'subP':
        c = r[1]
        return any(tuple(map(tuple, _rest_c(env, c))) == tuple(map(tuple, _rest_c(env, d))) and
                   _exp_c(env, c) == _exp_c(env, d) for d in r[2])
    return False


def _rows():
    """The entries `(function, kind, listed values)` of the rows family (`CoreMode/Fn/pcs_shape/RowData.lean`'s
    `rows`)."""
    return fnrules.lean_def('pcs_shape', 'RowData', 'rows')


def row_fam(k, r):
    """`CoreMode.Own.pcs_shape.rowFam` for the function `k`: the residual `r` holds at every row of `k`'s kind, its
    listed values at the row's fields."""
    for name, kind, vals in _rows():
        if name != k:
            continue
        if all(eval_res([(v, _at(row_fields(n, l), c)) for v, c in vals], r) for n, l in rows_of(kind)):
            return True
    return False


def fam(k, r):
    """A residual of the rows family of `k` (`CoreMode.Own.pcs_shape.fams`): the function is one of `RowData.lean`'s
    `rows`, and `r` holds at every row of its kind."""
    return row_fam(k, r)

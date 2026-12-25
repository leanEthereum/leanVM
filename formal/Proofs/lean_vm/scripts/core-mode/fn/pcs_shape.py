"""`pcs_shape`'s contracts (`sigc.py`): its specializations `pcs_shape__L{i}`, each writing the shape record of the
opening of `2^(PCS_MIN_VARIABLES + i)` words; and the rows family of the functions that read that record
(`row_fam`, the mirror of `CoreMode/Fn/pcs_shape/RowDefs.lean`'s `rowFam` over `RowData.lean`'s `rows`)."""
from sigseed import sig, cell, num, run
import fnrules

_CONSTS = {}


def _C(name):
    """The guest's constant `name`, read once."""
    if name not in _CONSTS:
        _CONSTS[name] = fnrules.guest_const(name)
    return _CONSTS[name]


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


def _runs(i):
    """The record's rows as runs over the levels, a field each, the variables a level leaves but at the final one:
    what a loop over the levels reads up to its bound."""
    levels = fnrules.guest_arr('PCS_LEVELS')[i]
    col = lambda f, n: run(cell(_C('PCS_HEAD') + _C(f), [(2, 1)]), num(0), num(n), _C('PCS_LS'), 0)
    return [col(f, levels) for f in ('LS_Q', 'LS_QB', 'LS_QR', 'LS_SQZ', 'LS_GRIND', 'LS_PAIR', 'LS_W', 'LS_CAP')] + \
        [col(f, levels - 1) for f in ('LS_MUSEL', 'LS_MU') if levels > 1]


# `pcs_shape(shape)`: the record's cells written, constants, its rows also as runs; it returns one word.
CONTRACTS = {k: sig(range(3), None, [3], post=[cell(o, [(2, 1)]) for o in _cells(i)], postR=_runs(i))
             for k, (i,) in fnrules.shapes('pcs_shape').items()}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

# ---- the rows family (`CoreMode.Own.pcs_shape.rowFam`) ----

CAP = 2 ** 62


_TABS = {}


def _tab(name):
    """The guest's table `name`, read once."""
    if name not in _TABS:
        _TABS[name] = fnrules.guest_arr(name)
    return _TABS[name]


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
            w, _sub(mu, _C('PCS_LEVEL_MU_MIN')), mu, _sub(capd, _C('PCS_CAP_MIN')), 2 ** capd, _sub(levels_of(n), 2),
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


# ---- the cursor family (`CoreMode.Own.pcs_shape.curFam`, `CursorDefs.lean`) ----


def round_reads(b):
    """`roundReads`: the words a fold round reads at the grind width `b`."""
    return 2 if b == 0 else 3


def folds_of(l):
    """`foldsOf`."""
    return _C('PCS_FOLD_0') if l == 0 else _C('PCS_FOLD')


def reads_of(n, l):
    """`readsOf`: the words level `l` of size `n` reads."""
    f = row_fields(n, l)
    tail = 2 ** f[23] + 1 + 2 * f[23] if l + 1 == levels_of(n) else 4
    return round_reads(f[5]) * folds_of(l) + tail


def cur_off(n, l):
    """`curOff`: the cursor's offset at level `l`."""
    return sum(reads_of(n, i) for i in range(l))


def cur_field(n, l, code):
    """`curField`: a cursor value's offset at the row, by code."""
    f = row_fields(n, l)
    a = cur_off(n, l) + round_reads(f[5]) * folds_of(l)
    return _at([cur_off(n, l), a, a + 2 ** f[23] + 1], code)


def _subst_c(u, al, c):
    """`substC`: a cell `(bases, offset)` with each cursor value of `al` replaced by the slot `u`."""
    e, x, rest = 0, 0, []
    for b, k in c[0]:
        a = _env_get(al, b)
        if a is None:
            rest.append((b, k))
        else:
            e, x = e + k, x + a * k
    return (tuple(rest) + (((u, e),) if e else ()), x + c[1])


def _subst_i(u, al, i):
    """`substI`."""
    if i[0] == 'num':
        return i
    if i[0] == 'val':
        a = _env_get(al, i[1])
        return i if a is None else ('mono', (((u, 1),), a))
    return (i[0], _subst_c(u, al, i[1]))


def _subst_r(u, al, r):
    """`substR`."""
    return (_subst_c(u, al, r[0]), r[1], _subst_i(u, al, r[2]), _subst_i(u, al, r[3]))


def subst_res(u, al, r):
    """`substRes`."""
    k = r[0]
    if k == 'lt':
        return ('lt', _subst_i(u, al, r[1]), _subst_i(u, al, r[2]))
    if k == 'sub':
        return ('sub', _subst_c(u, al, r[1]), _subst_r(u, al, r[2]))
    if k == 'subR':
        return ('subR', _subst_r(u, al, r[1]), _subst_r(u, al, r[2]))
    if k == 'under':
        return ('under', r[1], subst_res(u, al, r[2]))
    if k == 'subP':
        return ('subP', _subst_c(u, al, r[1]), [_subst_c(u, al, d) for d in r[2]])
    return r


def _sub_rm(env, q, r):
    """`subRmB`: a run inside a run whose stride divides its own."""
    (qb, qs, qlo, qhi), (rb, rs, rlo, rhi) = q, r
    if rs == 0 or qs % rs:
        return False
    t = _step(env, qb, rb, rs)
    ql, qh, rl, rh = (_exp_i(env, i) for i in (qlo, qhi, rlo, rhi))
    if None in (t, ql, qh, rl, rh) or max(ql, qh, rl, rh) >= CAP:
        return False
    m = qs // rs
    return qh <= ql or (rl <= t + m * ql and t + m * (qh - 1) < rh)


def eval_c(env, r):
    """`evalC`: `eval_res`, and a run inside a run of a stride dividing its own."""
    if r[0] == 'subR':
        return eval_res(env, r) or _sub_rm(env, r[1], r[2])
    if r[0] == 'under':
        def no(c):
            e = _env_get(env, c[1]) if c[0] == 'arm' else None
            return e is not None and e != c[2] and e < CAP and c[2] < CAP
        return any(no(c) for c in r[1]) or eval_c(env, r[2])
    return eval_res(env, r)


def cur_fam(k, v, r):
    """`CoreMode.Own.pcs_shape.curFams` for the function `k`: the residual `r` holds at every row of `k`'s kind, its
    listed counts at the row's fields and its cursor values at the row's offsets past the word of the value `v`."""
    curs = dict(fnrules.lean_def('pcs_shape', 'CursorData', 'curVals')).get(k)
    if curs is None:
        return False
    for name, kind, vals in _rows():
        if name == k:
            return all(eval_c([(x, _at(row_fields(n, l), c)) for x, c in vals],
                              subst_res(v, [(x, cur_field(n, l, c)) for x, c in curs], r))
                       for n, l in rows_of(kind))
    return False


def _run_ghost(r):
    """The ghost a residual's run is based at (`[ghost]·…`, under any conditions), or None."""
    import infer
    while r[0] == 'under':
        r = r[2]
    if r[0] not in ('sub', 'subR'):
        return None
    bases = r[2][0][0]
    return bases[0][0] if len(bases) == 1 and bases[0][1] == 1 and bases[0][0] >= infer.GB else None


def cur_ghost(k, r):
    """A level function's `ghost` hook: `r` is of `k`'s cursor family, the stream's word the ghost its run is based
    at."""
    v = _run_ghost(r)
    return v is not None and cur_fam(k, v, r)


def cur_sub(k, c, run):
    """A level function's `sub` hook: a cell past one of `k`'s cursor values is stated in the stream's run `run`,
    under its site's path."""
    curs = dict(fnrules.lean_def('pcs_shape', 'CursorData', 'curVals')).get(k)
    if curs is None or len(c[0]) != 1 or c[0][0][1] != 1 or c[0][0][0] not in dict(curs):
        return None
    return ('under', None, ('sub', c, run))


# ---- the hooks of the functions that read the shape record ----


def stream_hooks(names):
    """The hooks `ghost` and `sub` of the functions `names`, which are passed the opening's stream (their `LK_LOOPS`): a
    residual of the cursor family, its run the stream's (`cur_ghost`); and a read past one of the cursor values, a cell
    of the stream's run under the site's path (`cur_sub`)."""
    def ghost(k, r):
        return fnrules.I.callee(k) in names and cur_ghost(fnrules.I.callee(k), r)

    def sub(k, c):
        import sem
        if fnrules.I.callee(k) not in names or sem.lk_res_run(k) is None:
            return None
        return cur_sub(fnrules.I.callee(k), c, sem.lk_res_run(k))
    return ghost, sub


def rooted_hooks(names):
    """The hooks `arm_root` and `res_filter` of the functions `names`, whose heap certificate is split at a selector
    (their `split`). Each arm starts on the path holding its arm's condition (`HCert.rooted`): its residuals are stated
    under it, for the rows family, which takes them at the rows of that arm. The residuals the solver states at it are
    of a family: a fact of the pass that no family takes is left to the families' own facts, stated under the arm
    (`callcres.fam_facts`)."""
    def arm_root(k):
        return fnrules.I.callee(k) in names

    def res_filter(k, r):
        if fnrules.I.callee(k) not in names:
            return True
        import callcres
        return callcres.res_ok(k, [r])
    return arm_root, res_filter

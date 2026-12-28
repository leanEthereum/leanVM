"""`open_stacked`'s rules: its arms, by stack log (`scripts/count`)."""
import fnrules
import re


def count_arms(g):
    """The opening arms `open_stacked__L{m}`, `m` from `0` (`gen.G.os_names`)."""
    ns = [n for n in g.by if re.fullmatch(r'open_stacked__L\d+', n)]
    out = ['open_stacked__L%d' % m for m in range(len(ns))]
    assert sorted(out) == sorted(ns), ns
    return out


# counted by its tree's shape (`vscount`): its frame, each call's callee's bound, the largest of each dispatch's
# arms', `level_queries`' within a ratio of its words (its rule file's `RATIO_WORDS`)
COUNT_SHAPE = {k: 'V' for k in __import__('fnrules').shapes('open_stacked')}


def count_walk(C, k, n):
    """An arm's instructions at the opcode index `k`, from the `V` counts (`Count.osCntL`): its frame's weight and,
    for each call statement, the largest of its callees' bounds: `level_queries`' within its ratio of its words, another
    callee's certificate at the exponents the arm passes it, the largest over them (`vsos.asgs`, `Count.osAsgs`). None
    for another function."""
    import re
    import vscount, vsos
    m = re.fullmatch(r'open_stacked__L(\d+)', n)
    if m is None or n not in {vscount.L(a) for a in COUNT_SHAPE}:
        return None
    arm = int(m.group(1))

    def kid(f):
        if f in vscount.ratio_words():
            return C.weight(k, f)
        vals = [vsos.stat_at(C.certs[k][f], a) for a in vsos.asgs(arm, f)]
        assert vals and None not in vals, (n, f, C.certs[k][f])
        return max(vals)
    t = C.om[k][n]
    for st in C.g.fns[C.g.by[n]]['body']:
        if st[0] in ('call', 'callIf', 'dispatch'):
            t += max(kid(f) for f in ([st[1]] if st[0] == 'call' else [st[2]] if st[0] == 'callIf' else st[2]))
        else:
            assert st[0] in ('atom', 'ret', 'match'), (n, st[0])
    return t

# a pointer to the sponge at entry (parameter 1) (`sigc.SPONGE`)
SPONGE = {k: (1, None) for k in fnrules.names('open_stacked')}


def _stream_words(m):
    """The stream words arm `m` reads: each level's rounds (two words each), each non-final level's root halves, OOD
    value and nonce, the final level's polynomial and nonce, the closing rounds."""
    row = m * fnrules.guest_const('LIG_MAX_LEVELS')
    n = fnrules.guest_arr('LIG_N_LEVELS')[m]
    folds = fnrules.guest_arr('LIG_FOLDS')[row:row + n]
    return 2 * sum(folds) + 4 * (n - 1) + fnrules.guest_arr('LIG_YR_LEN')[m] + 1 + \
        2 * fnrules.guest_arr('LIG_YR_LOG_LEN')[m]


def _contract(m):
    """`open_stacked__L{m}(rate_sel, fs0, target, commit_root_0, commit_root_1, g_total, cursor, tabs, g_squares)`: its
    stream words from the cursor read (`_stream_words`); the tables at `tabs` and the exponent table's rows at
    `g_squares` read; the stream words and the tables held, the point and `1 + point` (returns 1 and 2) written at
    return."""
    from sigseed import sig, cell, num, ex, run
    n = _stream_words(m)
    tabs = cell(0, [(9, 1)])
    win = fnrules.guest_const('WIN_TAB_LEN')  # the window table, then the split tables
    size = win + 2 * fnrules.guest_const('SPLIT_TAB_LEN')
    held = [run(tabs, num(0), ex(2, c), 1, 0) for c in (1, 5, 29, 61, 125, win - 3)] + \
        [run(tabs, num(0), num(h), 1, 0) for h in (2, 4, 8, 32, 64, 128, size)]
    return sig(
        range(11), None, [11, 12, 13, 14, 15],
        pre=[cell(k, [(8, 1)]) for k in range(n)],
        preR=[run(tabs, num(0), num(4), 1, 0), run(tabs, num(0), num(size), 1, 0)] +
        [run(cell(0, [(10, 1)]), num(0), num(16), 1, 34 + 16 * j) for j in range(11)],
        postR=[run(cell(0, [(8, 1)]), num(0), num(n), 1, 0)] + held +
        [run(cell(0, [(c, 1)]), num(0), num(40), 1, 0) for c in (12, 13)])


CONTRACTS = {k: _contract(int(m.group(1))) for k in fnrules.names('open_stacked')
             for m in [re.fullmatch(r'open_stacked__L(\d+)', k)] if m}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []


# ---- its rate values (`CoreMode.armExpB`, its family `CoreMode.Own.open_stacked.fams`, `expFam`)

def _os(k):
    return re.fullmatch(r'open_stacked__L\d+', k) is not None


def _pow(c):
    """`CoreMode.powOf1`: the exponent of the constant word `c = g^e` the guest's powers name, `1` at `0`."""
    import infer
    if c is None or c[1] != 0:
        return None
    return 0 if c[0] == 1 else dict(infer.D['pows']).get(c[0])


def arm_exp(k, x):
    """`CoreMode.armExpB`: `x` copied from a constant `g^e` in every arm of a top-level `match` before any statement
    that may return (`level_rate`'s values, bound once by its `match`): the least bound `max e + 1`, or None."""
    import infer as I
    import heapc
    for s in I.CORE[k][1]:
        if s[0] == 'match' and s[2]:
            es = []
            for arm in s[2]:
                atoms = []
                for t in arm:
                    if t[0] == 'a':
                        atoms.append(t[1])
                    elif not heapc.noret(t):
                        break
                cs = {a[1]: a[2] for a in atoms if a[0] == 'const'}
                e = next((_pow(cs.get(a[2])) for a in atoms if a[0] == 'copy' and a[1] == x and _pow(cs.get(a[2])) is not None),
                         None)
                if e is None:
                    break
                es.append(e)
            else:
                return max(es) + 1
        if not heapc.noret(s):
            return None
    return None


def arg_bound(k, x):
    return arm_exp(k, x) if _os(k) else None


def _sels(k):
    """The selectors of the top-level `match`es before any statement that may return, with their numbers of arms
    (found once for each function)."""
    if k not in _SELS:
        import infer as I
        import heapc
        out = []
        for s in I.CORE[k][1]:
            if s[0] == 'match':
                out.append((s[1], len(s[2])))
            if not heapc.noret(s):
                break
        _SELS[k] = tuple(out)
    return list(_SELS[k])


_SELS = {}


def sel_pts(k, r):
    """`CoreMode.Own.open_stacked.selPts`: a cell `[B]·[J]·g^o`, `J` a top-level `match`'s selector of `m` arms, one of
    the points `[B]·g^(o + t)`, `t < m` (`pos_totals[rate_sel]`)."""
    if r[0] != 'subP' or len(r[1][0]) != 2 or any(e != 1 for _, e in r[1][0]):
        return False
    (a, _), (b, _) = r[1][0]
    for B, J in ((a, b), (b, a)):
        for x, m in _sels(k):
            if x == J and m <= 64 and all((((B, 1),), r[1][1] + t) in r[2] for t in range(m)):
                return True
    return False


def fam(k, r):
    """`CoreMode.Own.open_stacked.fams`: `expFam` (`e(x) < n`, `x` pinned below `n`, `callcres.val_exp`) or `selPts`."""
    import callcres
    if not _os(k):
        return False
    if r[0] == 'lt' and r[1][0] == 'val' and r[2][0] == 'num' and r[2][1] < 2 ** 62:
        import infer
        return callcres.val_exp(infer.CORE[k][1], r[1][1], 0, r[2][1])
    return sel_pts(k, r)


# a read at a selector among the points it can be (`sel_pts`) wants the solver's `lastres` form
FEATURES = {k: [{'lastres'}] for k in __import__('fnrules').shapes('open_stacked')}


def fact(EM, base):
    """The solver's fact `e(x) < n` of a top-level selector `x` of `m <= n` arms (the `sel` family), at offset `0`."""
    def f(self, st, a, b):
        if not _os(self.k) or b[0] or not b[1] < 2 ** 62 or a[1] != 0 or len(a[0]) != 1 or a[0][0][1] != 1:
            return None
        x = a[0][0][0]
        if EM.C.idxF(st.env, ('val', x)) != (((x, 1),), 0):
            return None
        if any(x2 == x and m <= b[1] for x2, m in _sels(self.k)):
            return [self.use(('sel', x, 0, b[1]), ('lt', ('val', x), ('num', b[1])))]
        return None
    return f


# ---- its heap certificate split at the rate selector (`CoreMode.heapOkC`, `HCert.arms`): each rate's arm checked with
# its own `level_rate` constants and its own `level_positions` arm's guarantees, which `level_residual` reads

def split(k):
    """`(x, n)`: the rate selector (its first top-level `match`'s) and its arms."""
    if not _os(k):
        return None
    s = _sels(k)
    return s[0] if s else None


def res_filter(k, r):
    """The residuals the solver states at it are of a family (the pool's facts the solver may use there)."""
    if not _os(k):
        return True
    import callcres
    return callcres.res_ok(k, [r])

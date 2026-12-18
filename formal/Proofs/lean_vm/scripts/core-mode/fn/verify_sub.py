"""`verify_sub`'s rules: its exponent family (`CoreMode.Own.verify_sub.vsExp`, its soundness `vsExp_inst`)."""
import fnrules
from fnrules import val, lean_def, lean_def_at
from sigseed import sig, cell, num, run, ex, lt

CAPE = 2 ** 62

# its values' exponent bounds, the products naming one, the orders `e(x) <= e(y) + c`, the cursors in its stream
# with room for `208` words (`CoreMode.vsPows`, `vsMuls`, `vsLes`, `vsCurs`), as its Lean data says
VS_POWS = {v: (lo, hi) for v, lo, hi in lean_def('verify_sub', 'Fam', 'vsPows')}
VS_MULS = {ab: x for ab, x in lean_def('verify_sub', 'Fam', 'vsMuls')}
VS_LES = lean_def('verify_sub', 'Fam', 'vsLes')
VS_CURS = lean_def('verify_sub', 'Fam', 'vsCurs')
VS_STREAM, VS_ROOM = val('verify_sub', 'stream'), 208

# its contract: the exponent table at `g_squares` (frame cell 6) that `exponent_tables` writes (`expTabN` words, and its
# words below `g_squares`), which it reads and holds at return; `defer_out` (frame cell 7) written
_G = cell(0, [(6, 1)])
_EXP_N = lean_def_at('B1/Bits/Tables.lean', 'expTabN')
CONTRACTS = {'verify_sub': sig(
    range(8), None, [], pre=[cell(0, [(6, 1)])],
    preR=[run(_G, num(0), num(_EXP_N), 1, 0), run(_G, num(1), num(34), 1, 2 ** 64 - 2)],
    postR=[run(_G, num(0), num(_EXP_N), 1, 0), run(_G, num(2 ** 64 - 1), num(2 ** 64 + 32), 1, 0),
           run(cell(0, [(7, 1)]), num(0), num(24), 1, 0)]),
    # its loop (`xk, tau_keccak_g, rho, chi`): the table's point `chi` read and copied into `rho` from `xk` to
    # `tau_keccak_g`
    'verify_sub_loop0': sig(range(6), 6, [], preR=[run(cell(0, [(5, 1)]), ex(2), ex(3), 1, 0)],
                            term=[lt(ex(2), ex(3))], postL=[run(cell(0, [(4, 1)]), ex(2), ex(3), 1, 0)])}


def vs_iv(i):
    """`CoreMode.vsIv`: an index's base (or None), offset and exponent bounds."""
    if i[0] == 'num':
        return (None, i[1], i[1], i[1])
    if i[0] == 'val':
        bs, off = ((i[1], 1),), 0
    else:
        bs, off = i[1]
    if len(bs) == 1 and bs[0][1] == 1:
        x = bs[0][0]
    elif len(bs) == 2 and bs[0][1] == 1 and bs[1][1] == 1 and (bs[0][0], bs[1][0]) in VS_MULS:
        x = VS_MULS[(bs[0][0], bs[1][0])]
    else:
        return None
    if x not in VS_POWS:
        return None
    lo, hi = VS_POWS[x]
    return (x, off, lo + off, hi + off)


def fam(k, r):
    """`CoreMode.vsExp`: a residual of its exponent family: an order, a cell or a run past a cursor in its stream."""
    if k != 'verify_sub':
        return False
    if r[0] == 'under':
        return fam(k, r[2])
    if r[0] == 'lt':
        a, b = vs_iv(r[1]), vs_iv(r[2])
        if a is None or b is None or not (a[3] < CAPE and b[3] < CAPE):
            return False
        return a[3] < b[2] or (a[0] is not None and b[0] is not None and
                               any(x == a[0] and y == b[0] and a[1] + c < b[1] for x, y, c in VS_LES))
    if r[0] == 'sub':
        c, q = r[1], r[2]
        return q == _STREAM and len(c[0]) == 1 and c[0][0][0] in VS_CURS and c[0][0][1] == 1 and c[1] < VS_ROOM
    if r[0] == 'subR':
        return r[2] == _STREAM and vs_room(r[1]) is not None
    return False


_STREAM = ((((VS_STREAM, 1),), 0), 1, ('num', 0), ('num', 8192))


def vs_room(q):
    """`CoreMode.vsRoom`: a run `x·y^e·g^o·g^(S·[lo, hi))` from a cursor `x` (`VS_CURS`), `y` (if any) and a value
    bound `hi` of `VS_POWS`: its last index's bound `o + e·b_y + S·(b_hi - 1)` past the cursor, if below `208`; else
    None."""
    (bs, off), S, lo, hi = q
    if len(bs) == 1 and bs[0][0] in VS_CURS and bs[0][1] == 1:
        t = off
    elif len(bs) == 2 and any(x in VS_CURS and ex == 1 and y in VS_POWS for (x, ex), (y, _) in (bs, bs[::-1])):
        (x, ex), (y, e) = bs if bs[0][0] in VS_CURS and bs[0][1] == 1 else bs[::-1]
        t = off + e * VS_POWS[y][1]
    else:
        return None
    if hi[0] == 'num' and hi[1] < CAPE:
        H = hi[1]
    elif hi[0] == 'val' and hi[1] in VS_POWS:
        H = VS_POWS[hi[1]][1]
    else:
        return None
    t += S * (H - 1) if H else 0
    return t if t < VS_ROOM else None


def sub(k, c):
    """A cell of its stream past a cursor (`vsExp`'s `sub`), as the residual its family proves, or None."""
    r = ('sub', c, _STREAM)
    return r if fam(k, r) else None


def exp_bound(k, x):
    """Its exponent bound of `x` (`vsExp`), plus one."""
    return VS_POWS[x][1] + 1 if k == 'verify_sub' and x in VS_POWS else None


arg_bound_mono = exp_bound

_SIGS = {}


def res_filter(k, r):
    """The residuals the solver states at it are of a family (the pool's facts the solver may use there)."""
    if k != 'verify_sub':
        return True
    import callcres
    if not _SIGS:
        import route
        _SIGS.update(route.sigs())
    return callcres.res_ok(k, [r], _SIGS)


# ---- its counts (`scripts/count`)

# counted by its tree's shape in the `V` family; its frame weight in `VsCountData`: module, order
COUNT_SHAPE = {'verify_sub': 'V'}
# its point-copy loop within a ratio of its words bound, `vsBsWith`'s slot `32 · Krho + fs`, `Krho` its words per
# iteration, its frame (it calls nothing; `Count/VsWords`' `Krho`, from its certificate) (`Count/RatioV`): order, Lean
# name
RATIO_WORDS = {'verify_sub_loop0': lambda C, n: 32 * C.fs(n) + C.fs(n)}
RATIOV = {'verify_sub_loop0': (5, 'Vlp')}
COUNT_OM = {'verify_sub': ('VsCountData', 0)}


def vs_st(g):
    """Its statically bounded callees but its opening arm: its static calls, then the arms of its other dispatches
    (`squeeze_point_from`'s by the stack log), each once, in order; not the
    callees counted otherwise (ratio-bounded or by their trees' shapes, `vscount`)."""
    import vscount
    skip = set(vscount.shaped()) | set(vscount.ratio_words())
    osN = g.os_names()
    calls, arms = [], []
    for st in g.fns[g.by[vscount.L('verify_sub')]]['body']:
        if st[0] == 'call' and st[1] not in skip and st[1] not in calls:
            calls.append(st[1])
        elif st[0] == 'dispatch' and st[2] != osN:
            arms += [f for f in st[2] if f not in arms]
    return calls + arms


def vs_counts(C, k):
    """Its instructions at each opening arm, at the opcode index `k`, from the `V` counts: its point-copy loop within
    its ratio of `32 · Krho` words and its frame (the `KECCAK` table's log-height, at most `28`, bounds its iterations)."""
    import vscount
    n, osN = vscount.L('verify_sub'), C.g.os_names()
    lp = vscount.L('verify_sub_loop0')

    def call_if(f):
        assert f == lp, f
        return C.weight(k, f)
    return [C.walk(k, n, call_if, dispatch=lambda fs: C.weight(k, osN[c]) if fs == osN else None)
            for c in range(len(osN))]


def count_parts(g, OPS):
    """`VsCountData`'s tables of its callees and its counts at each opening arm."""
    import vscount
    C, lst, opdefl = vscount.cnt(g, 'V'), vscount.lst, vscount.opdefl
    osN, VS_ST = g.os_names(), vs_st(g)
    A = len(osN)
    rw = vscount.ratio_words()
    rb = [st[1] if st[0] == 'call' else st[2] for st in g.fns[g.by[vscount.L('verify_sub')]]['body']
          if (st[0] == 'call' and st[1] in rw) or (st[0] == 'callIf' and st[2] in rw)]
    rb = [rw[f](C, f) if callable(rw[f]) else rw[f] for f in rb]
    assert len(rb) == 3, rb
    T = [vs_counts(C, k) for k in range(len(OPS))]

    def out():
        for c in range(A): print('vscount: arm %d: %s' % (c, [T[k][c] for k in range(len(OPS))]))
    return [
        dict(mod='VsCountData', key=0,
             names=['/-- `verify_sub`\'s statically bounded callees but its opening arm. -/\ndef vsStNames : List FnId := %s\n'
                    % fnrules.fn_ids(VS_ST),
                    '/-- Their core indices. -/\ndef vsStJ : List ℕ := %s\n' % lst(g.by[n] for n in VS_ST)],
             tables=[opdefl(OPS, 'kcOsT', '`open_stacked__L{c}`\'s instructions, by `c`: its frame and its callees\' '
                            'bounds, `level_queries`\' within the ratios `krLqA` of its words (`Count.wSBos`).',
                            lambda k: [C.weight(k, n) for n in osN]),
                     opdefl(OPS, 'kcVsStT', 'The instructions of `vsStNames`.', lambda k: [C.stat(k, n) for n in VS_ST])],
             check=['  (List.range %d).all (fun i => kvOkB op (vsStJ.getD i 0) (vsStNames.getD i 0) &&\n'
                    '    kvSBJ op (vsStJ.getD i 0) == (kcVsStT op).getD i 0)' % len(VS_ST)]),
        dict(mod='VsCountData', key=5, out=out,
             names=['/-- `verify_sub`\'s three ratio-bounded callees\' words (their rule files\' `RATIO_WORDS`), in its '
                    'body\'s order: `verify_bus_gkr`, the point-copy loop `verify_sub_loop0`, `verify_keccak`. -/\n'
                    'def vsRatioWords : List ℕ := %s\n' % lst(rb)],
             tables=[opdefl(OPS, 'vsCountT', '`verify_sub`\'s instructions at the arm `c`, its three ratio-bounded callees '
                            'within `%d`, `%d`, `%d` words.' % tuple(rb), lambda k: T[k])])]

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = [
    'LeanVM/Guest/Budget/VsCount.lean',
    'LeanVM/Guest/Count/VsBound.lean',
    'LeanVM/Guest/Count/VsWords.lean',
    'LeanVM/Guest/Count/VsWB.lean',
]

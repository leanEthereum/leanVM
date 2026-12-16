# The levels' Johnson certificates of leanPCS's query table (`LeanPcs.queryTable`), and the exact
# check that every verifier message of the round-by-round analysis is within its target.
#
# For every valid shape `(n, R)` and level of `LeanPcs.ladder n R`, a certificate `(D, logN, e, s)`:
# the degree `D = laneLen - 1`, the block length `2^logN`, `logN = mainVars + logInvRate`, the
# slack `η = e / 2^22` and the bracket `s / 2^40 ≤ √(D / n) ≤ (s + 1) / 2^40`. It is
# `LeanVM.Protocol.Whir.Params.Cert` at an arbitrary degree: the threshold `A = thrHi`, the
# exception count `exc = excHi` of ArkLib's Johnson line agreement, the list `L = jl n A D`.
#
# The entries of a shape, each a probability, `|E| = 2^192`, a query message after its grind:
#
#   batch   level i     c L_i / |E|, c = 3 at level 0 and 1 after
#   fold    level i     (2 L_i + f exc_i) / |E|, f = 2^(ℓ_i - 1) (the lane union) or 1
#   ood     level i     C(L_(i+1), 2) (logLaneLen_i + 1) / |E|
#   query   level i     (((A_i - 1) / n_i)^t_i + (t_i + 1) L_(i+1) / |E|) / 2^17, the last
#                       level without the list
#   gamma   last level  (L + exc) / |E|
#   tail    last level  2 / |E|
#   ood0    level 0     C(L_0, 2) (n + 1) / |E|, the commitment's points as the search counts them
#   coll    level 0     C(L_0, 2) / |E|, per hash query
#   fit     level 0     L_0 / |E|, per hash query
#
# `ε_max` is the largest of the entries down to `tail`. Every entry but a level's own query falls
# as its slack grows, and the query entry rises. So the largest slacks whose query entries are at
# most `τ`, taken from the last level to the first (`certs_at`), are the largest that certificates
# with entries at most `τ` can have, and a shape certifies at `τ` exactly when they pass.
#
# The table holds those slacks at `τ = (1 - MARGIN) / 2^128`. Untrusted: the kernel checks it
# (`LeanVM.Pcs.Params.Check`'s `pcsShapeOK_all`). Run from this directory:
#   python3 -I gen.py              writes `LeanVM/Pcs/Params/Table.lean`
#   python3 -I gen.py --check      fails if `Table.lean` is not what it would write
#   python3 -I gen.py --print      prints the table (`--no-lane` for f = 1)
#   python3 -I gen.py --report     every shape's verdict, margin and certificates, as Markdown
#   python3 -I gen.py --leanvm     the same logic on leanVM's ladder, against its `certTable`
import ast
import os
import re
import sys
from fractions import Fraction as F
from math import comb, isqrt, log2

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.join(HERE, '..', '..', '..', '..', '..')
LEAN_PCS = os.path.join(REPO, 'formal', 'Spec', 'Schemes', 'LeanPcsVerifier.lean')
LEAN_PARAMS = os.path.join(REPO, 'formal', 'Spec', 'Verifier', 'Parameters.lean')
LEAN_DEPLOYED = os.path.join(
    HERE, '..', '..', 'LeanVM', 'Protocol', 'Whir', 'Params', 'Deployed.lean')
LEAN_TABLE = os.path.join(HERE, '..', '..', 'LeanVM', 'Pcs', 'Params', 'Table.lean')
RUST_PCS = os.path.join(REPO, 'crates', 'lean_pcs', 'verifier', 'src', 'whir.rs')
RUST_WHIR = os.path.join(REPO, 'crates', 'verifier', 'src', 'whir.rs')
RUST_TRANSCRIPT = os.path.join(REPO, 'crates', 'verifier', 'src', 'transcript.rs')

S = 2 ** 40  # `sqrtDen`
N = 2 ** 22  # `slackDen`
Q = 2 ** 192  # `|E|`

# What the table leaves of `2^-128`, as a fraction of it, for the per-query terms outside `ε_max`.
MARGIN = F(1, 8)


# The sources


def lean_nat(src, name):
    return int(re.search(r'def %s : Nat := (\d+)' % name, src).group(1))


def rust_const(src, name):
    return int(re.search(r'const %s: \w+ = (\d+);' % name, src).group(1))


def need(src, text):
    assert text in src, 'the source no longer has: ' + text


def read_sources():
    """The constants and the query table of the Lean statement, checked against the Rust."""
    pcs, par = open(LEAN_PCS).read(), open(LEAN_PARAMS).read()
    c = {k: lean_nat(par, k) for k in [
        'initialFold', 'subsequentFold', 'initialReduction', 'subsequentReduction',
        'residualMaxLog', 'queryGrindingBits', 'securityBits']}
    c['minVariables'] = lean_nat(pcs, 'minVariables')
    c['maxVariables'] = lean_nat(pcs, 'maxVariables')
    # What `ladder` hard-codes.
    need(pcs, 'def firstFold (n : Nat) : Nat := min (n - 12) Whir.initialFold')
    need(pcs, 'let maskLen := if i = 0 then 2 * 3 else 2')
    need(pcs, 'let seedMaskAuxLen := queries + 1 + maskLen + auxLen')
    need(pcs, 'let nextAuxLen := (seedMaskAuxLen + 2 ^ next) / 2 ^ next')
    need(pcs, 'minVariables ≤ shape.n ∧ shape.n ≤ maxVariables ∧ 1 ≤ shape.logInvRate ∧ '
         'shape.logInvRate ≤ 4')
    i = pcs.index('def queryTable')
    body = pcs[pcs.index(':=', i) + 2:pcs.index(']]]', i) + 3]
    table = ast.literal_eval(body.strip())
    rp, rw, rt = open(RUST_PCS).read(), open(RUST_WHIR).read(), open(RUST_TRANSCRIPT).read()
    r = dict(initialFold=rust_const(rw, 'INITIAL_FOLDING_FACTOR'),
             subsequentFold=rust_const(rw, 'SUBSEQUENT_FOLDING_FACTOR'),
             initialReduction=rust_const(rw, 'RS_DOMAIN_INITIAL_REDUCTION_FACTOR'),
             subsequentReduction=rust_const(rw, 'RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR'),
             residualMaxLog=rust_const(rw, 'RESIDUAL_MAX_LOG'),
             queryGrindingBits=rust_const(rw, 'QUERY_GRINDING_BITS'),
             securityBits=rust_const(rt, 'SECURITY_BITS'),
             minVariables=rust_const(rp, 'MIN_VARIABLES'),
             maxVariables=rust_const(rp, 'MAX_VARIABLES'))
    assert r == c, (r, c)
    assert (rust_const(rw, 'MIN_LOG_INV_RATE'), rust_const(rw, 'MAX_LOG_INV_RATE')) == (1, 4)
    need(rp, '(n - 12).min(INITIAL_FOLDING_FACTOR)')
    need(rp, 'let mask_len = if i == 0 { 2 * EXT_DEG } else { 2 };')
    i = rp.index('const WHIR_QUERIES')
    body = rp[rp.index('] = [', i) + 4:rp.index('\n];', i) + 2]
    assert ast.literal_eval(body.replace('&', '')) == table, 'WHIR_QUERIES is not queryTable'
    return c, table


C, QT = read_sources()
B = C['securityBits']
GRIND = C['queryGrindingBits']
MINV, MAXV = C['minVariables'], C['maxVariables']
SHAPES = [(n, R) for R in range(1, 5) for n in range(MINV, MAXV + 1)]
TARGET = (1 - MARGIN) / 2 ** B


# The ladder


def first_fold(n):
    return min(n - 12, C['initialFold'])


def whir_levels_from(fuel, rem, pf, pr, red):
    """`LeanVM.Parameters.Whir.levelsFrom`."""
    if fuel == 0 or rem <= C['residualMaxLog']:
        return []
    rate = pr + pf - red
    fold = min(C['subsequentFold'], rem)
    return [(fold, rate)] + \
        whir_levels_from(fuel - 1, rem - fold, fold, rate, C['subsequentReduction'])


def ladder_shape(n, R):
    """`LeanPcs.ladderShape`."""
    f = first_fold(n)
    return [(f, R)] + whir_levels_from(n, n - f, C['initialFold'], R, C['initialReduction'])


def rust_ladder_shape(n, R):
    """`ladder_shape` of `crates/lean_pcs/verifier/src/whir.rs`, as written there."""
    first = first_fold(n)
    shape = [(first, R)]
    rem, pf, pr, red = n - first, C['initialFold'], R, C['initialReduction']
    while rem > C['residualMaxLog']:
        rate = pr + pf - red
        fold = min(C['subsequentFold'], rem)
        shape.append((fold, rate))
        rem, pf, pr, red = rem - fold, fold, rate, C['subsequentReduction']
    return shape


class Level:
    """`LeanPcs.Level`, with the degree `D` and the log of the block length of its code."""

    def __init__(self, fold, R, t, main, mask, aux, pad):
        self.fold, self.R, self.t, self.main = fold, R, t, main
        self.mask, self.aux, self.pad = mask, aux, pad
        self.seed_mask = t + 1 + mask
        self.seed_mask_aux = self.seed_mask + aux
        self.lane_len = 2 ** main + self.seed_mask_aux
        self.log_lane_len = (self.lane_len - 1).bit_length()
        self.log_domain = main + R
        self.D, self.logN = self.lane_len - 1, self.log_domain

    def row(self):
        return (self.fold, self.R, self.t, self.main, self.mask, self.aux, self.pad,
                self.lane_len, self.log_lane_len, self.log_domain)


def levels_from(i, before, aux, shape, queries):
    """`LeanPcs.levelsFrom`."""
    if not shape or not queries:
        return []
    (fold, R), t = shape[0], queries[0]
    mask = 2 * 3 if i == 0 else 2
    sma = t + 1 + mask + aux
    if len(shape) > 1:
        nxt = shape[1][0]
        naux = (sma + 2 ** nxt) // 2 ** nxt
        pad = naux * 2 ** nxt - sma
    else:
        naux, pad = 0, 0
    return [Level(fold, R, t, before - fold, mask, aux, pad)] + \
        levels_from(i + 1, before - fold, naux, shape[1:], queries[1:])


def ladder(n, R):
    """`LeanPcs.ladder n R` at a valid shape, with `LeanPcs.LadderFacts`."""
    assert MINV <= n <= MAXV and 1 <= R <= 4
    queries = QT[R - 1][n - MINV]
    shape = ladder_shape(n, R)
    assert shape == rust_ladder_shape(n, R) and len(shape) == len(queries)
    lv = levels_from(0, n, 0, shape, queries)
    assert (3 <= len(lv) <= 7 and
            all(4 <= l.fold <= 6 and 1 <= l.t <= 244 and l.log_domain <= 64 and
                l.lane_len < 2 ** l.log_domain for l in lv) and
            lv[0].R == R and lv[0].fold == first_fold(n) and lv[0].aux == 0 and
            lv[0].main + lv[0].fold == n and all(l.fold == 4 and l.mask == 2 for l in lv[1:]) and
            all(1 <= l.pad and l.seed_mask < 2 ** l.main and
                l.seed_mask_aux + l.pad <= 2 ** l.main for l in lv[:-1]) and
            all(b.main + b.fold == a.main and a.seed_mask_aux + a.pad == b.aux * 2 ** b.fold
                for a, b in zip(lv, lv[1:])) and
            lv[-1].pad == 0 and 2 <= lv[-1].main <= 5 and lv[-1].lane_len <= 79), (n, R)
    return lv


# The certificate


def cd(a, b):
    return (a + b - 1) // b


def sub(a, b):
    return max(a - b, 0)


def jl(n, a, r):
    """`LeanVM.Protocol.Whir.jl`."""
    return n * (a - r) // (a * a - n * r)


def sqrtcert(D, n):
    """The largest `s` with `s / 2^40 ≤ √(D / n)`."""
    s = isqrt(D * S * S // n)
    while (s + 1) ** 2 * n <= D * S * S:
        s += 1
    while s * s * n > D * S * S:
        s -= 1
    return s


def thr_hi(logN, e, s):
    return cd(((s + 1) * N + e * S) * 2 ** logN, S * N)


class Vals:
    """`Cert`'s computed bounds and `Cert.OK`, at the degree `D` and the block length `2^logN`,
    with the Johnson gap and the list bound `jl n thrHi D`."""

    def __init__(self, c):
        D, logN, e, s = c
        n = 2 ** logN
        thrHi = thr_hi(logN, e, s)
        thrLo = cd((s * N + e * S) * n, S * N)
        mHi = max(cd((s + 1) * N, 2 * e * S), 3)
        muHi = cd((2 * mHi + 1) * S, 2 * s) - 1
        hHi = cd((2 * mHi + 1) ** 2 * n, 12 * D) - 1
        excNum = (sub(2 * muHi, 1) * hHi + sub(n, D + 1) * muHi) * sub(thrLo, D) + \
            sub(n, D) * (hHi + muHi + 4 * D * muHi * hHi)
        excHi = excNum // (thrLo - D) if thrLo > D else 0
        gap = n * D < thrHi * thrHi
        # `1 ≤ D` and `D ≤ n - 2`, which `Cert.OK` has from `1 ≤ κ` and `1 ≤ R`.
        self.ok = (D >= 1 and D + 2 <= n and logN <= 64 and e > 0 and s > 0 and
                   s * s * n <= D * S * S and D * S * S <= (s + 1) ** 2 * n and
                   ((s + 1) * N + e * S) * n <= thrHi * S * N and
                   sub(thrLo, 1) * S * N < (s * N + e * S) * n and thrLo >= 1 and
                   (s + 1) * N <= mHi * 2 * e * S and mHi >= 3 and
                   (2 * mHi + 1) * S <= 2 * (muHi + 1) * s and
                   (2 * mHi + 1) ** 2 * n <= 12 * D * (hHi + 1) and D < thrLo and
                   excNum < (excHi + 1) * sub(thrLo, D) and gap)
        self.n, self.D, self.A, self.exc, self.m = n, D, thrHi, excHi, mHi
        self.L = jl(n, thrHi, D) if gap else Q


# The entries


def lane_factor(l, lane):
    """`2^(ℓ - 1 + lane)`, or `1` without the lane union (`lane = None`)."""
    return 1 if lane is None else 2 ** (l.fold - 1 + lane)


def entries(lv, vs, lane, n):
    """Every entry of a shape, as `(level, name, error, formula)`."""
    out, last = [], len(lv) - 1
    for i, (l, v) in enumerate(zip(lv, vs)):
        c, f = 3 if i == 0 else 1, lane_factor(l, lane)
        out.append((i, 'batch', F(c * v.L, Q), '%d·%d / 2^192' % (c, v.L)))
        out.append((i, 'fold', F(2 * v.L + f * v.exc, Q),
                    '(2·%d + %d·%d) / 2^192' % (v.L, f, v.exc)))
        p = F(v.A - 1, v.n) ** l.t
        ps = '(%d / 2^%d)^%d / 2^%d' % (v.A - 1, l.logN, l.t, GRIND)
        if i < last:
            L1 = vs[i + 1].L
            out.append((i, 'ood', F(comb(L1, 2) * (l.log_lane_len + 1), Q),
                        'C(%d, 2)·%d / 2^192' % (L1, l.log_lane_len + 1)))
            out.append((i, 'query', (p + F((l.t + 1) * L1, Q)) / 2 ** GRIND,
                        '%s + %d·%d / 2^%d' % (ps, l.t + 1, L1, 192 + GRIND)))
        else:
            out.append((i, 'gamma', F(v.L + v.exc, Q), '(%d + %d) / 2^192' % (v.L, v.exc)))
            out.append((i, 'query', p / 2 ** GRIND, ps))
            out.append((i, 'tail', F(2, Q), '2 / 2^192'))
    L0 = vs[0].L
    out.append((0, 'ood0', F(comb(L0, 2) * (n + 1), Q), 'C(%d, 2)·%d / 2^192' % (L0, n + 1)))
    out.append((0, 'coll', F(comb(L0, 2), Q), 'C(%d, 2) / 2^192' % L0))
    out.append((0, 'fit', F(L0, Q), '%d / 2^192' % L0))
    return out


OUTSIDE = ('ood0', 'coll', 'fit')


def eps_max(lv, certs, lane, n):
    """The largest entry of the verifier's messages."""
    rows = entries(lv, [Vals(c) for c in certs], lane, n)
    return max((r for r in rows if r[1] not in OUTSIDE), key=lambda r: r[2])


def query_ok(l, A, L1, tau):
    """A level's query entry at most `tau`, in integers, `L1` the next list (`None` at the last)."""
    n, t = 2 ** l.logN, l.t
    lhs = (A - 1) ** t * Q + ((t + 1) * L1 * n ** t if L1 is not None else 0)
    return lhs * tau.denominator <= tau.numerator * n ** t * Q * 2 ** GRIND


def max_slack(l, s, L1, tau):
    """The largest `e` whose query entry is at most `tau`, or `None`."""
    if not query_ok(l, thr_hi(l.logN, 1, s), L1, tau):
        return None
    lo, hi = 1, N
    while hi - lo > 1:
        m = (lo + hi) // 2
        if query_ok(l, thr_hi(l.logN, m, s), L1, tau):
            lo = m
        else:
            hi = m
    return lo


def certs_at(lv, tau):
    """The certificates with the largest slacks whose query entries are at most `tau`."""
    certs, L1 = [], None
    for l in reversed(lv):
        s = sqrtcert(l.D, 2 ** l.logN)
        e = max_slack(l, s, L1, tau)
        if e is None:
            return None
        certs.append((l.D, l.logN, e, s))
        L1 = Vals(certs[-1]).L
    return certs[::-1]


def passes(lv, certs, lane, tau, n):
    """Every certificate is checked and every entry is at most `tau`."""
    if certs is None:
        return False
    vs = [Vals(c) for c in certs]
    return all(v.ok for v in vs) and all(r[2] <= tau for r in entries(lv, vs, lane, n))


def certifies(lv, lane, tau, n):
    """Whether some certificates put every entry at most `tau`."""
    return passes(lv, certs_at(lv, tau), lane, tau, n)


def pow2(x):
    """`2^x` as an exact fraction, `x` a float."""
    return F(2.0 ** (x % 1)) * F(2) ** int(x // 1)


def best(lv, lane, n, lo=-70.0, hi=60.0):
    """The most bits over `B` at which the shape certifies, to `1e-9`."""
    assert certifies(lv, lane, pow2(-B - lo), n) and not certifies(lv, lane, pow2(-B - hi), n)
    while hi - lo > 1e-9:
        m = (lo + hi) / 2
        if certifies(lv, lane, pow2(-B - m), n):
            lo = m
        else:
            hi = m
    return lo


def lg(x):
    return log2(x.numerator) - log2(x.denominator)


# The Lean table


def table(lane):
    """The Lean definition of `pcsCertTable`."""
    rows = []
    for R in range(1, 5):
        row = []
        for n in range(MINV, MAXV + 1):
            lv = ladder(n, R)
            certs = certs_at(lv, TARGET)
            if not passes(lv, certs, lane, TARGET, n):
                sys.exit('the shape (%d, %d) does not certify' % (n, R))
            row.append(certs)
        rows.append(row)
    out = ['/-- The certificates `(D, logN, e, s)` of the levels of `ladder n logInvRate`, indexed by',
           '`logInvRate - 1`, then `n - minVariables`, then the level. -/',
           'noncomputable def pcsCertTable : List (List (List (Nat × Nat × Nat × Nat))) :=', '  [']
    for r, row in enumerate(rows):
        out.append('    -- rate exponent %d, n from %d to %d' % (r + 1, MINV, MAXV))
        out.append('    [')
        for j, certs in enumerate(row):
            end = ',' if j + 1 < len(row) else ']' + (',' if r < 3 else ']')
            cells = ['(%d, %d, %d, %d)' % c for c in certs]
            line = '      ['
            for k, cell in enumerate(cells):
                piece = cell + (', ' if k + 1 < len(cells) else ']' + end)
                if len(line) + len(piece.rstrip()) > 100:
                    out.append(line.rstrip())
                    line = '        '
                line += piece
            out.append(line)
    return '\n'.join(out)


MODULE = '''/-
  LeanVM.Pcs.Params.Table

  Generated by `scripts/lean-pcs-params/gen.py`; do not edit.
  The levels' Johnson certificates of leanPCS's query table.
-/

module

meta import LeanVM.Generated

generated_module

namespace LeanPcs

@[expose] public section

%s

end
end LeanPcs
'''


def module():
    return MODULE % table(0)


# The report


def sci(x):
    return '%.3e' % float(x)


def report():
    unit = F(1, 2 ** B)
    print('## Every shape: does it certify, and how far')
    print()
    print('`bits`: the most bits at which some certificates put every entry at most `2^-bits`. '
          '`spare`: the largest `k` at which the shape certifies at `2^-128` with the fold entry '
          '`(2 L + 2^(ℓ-1+k) exc) / |E|`.')
    print()
    print('| n | R | queries | f = 2^(ℓ-1): bits | at 2^-128 | spare | f = 1: bits | at 2^-128 |')
    print('|---|---|---|---|---|---|---|---|')
    for n, R in SHAPES:
        lv = ladder(n, R)
        with_lane, without = certifies(lv, 0, unit, n), certifies(lv, None, unit, n)
        spare = -1
        while certifies(lv, spare + 1, unit, n):
            spare += 1
        print('| %d | %d | %s | %.4f | %s | %d | %.4f | %s |' % (
            n, R, QT[R - 1][n - MINV], B + best(lv, 0, n), 'yes' if with_lane else '**NO**',
            spare, B + best(lv, None, n), 'yes' if without else '**NO**'))
    print()
    print('## The table\'s certificates, f = 2^(ℓ-1): the largest slacks with every entry at '
          'most (1 - %s) / 2^%d' % (MARGIN, B))
    print()
    print('`margin = 1 - ε_max 2^128`. `outside = (coll + fit) 2^128 + 2^-128`, the per-query '
          'terms outside `ε_max`.')
    print()
    print('| n | R | L_0 | ε_max at | -log2 ε_max | margin | outside | margin / outside | '
          'ε_max, exact |')
    print('|---|---|---|---|---|---|---|---|---|')
    room, table = {}, {}
    for n, R in SHAPES:
        lv = ladder(n, R)
        certs = certs_at(lv, TARGET)
        assert passes(lv, certs, 0, TARGET, n), (n, R)
        vs = [Vals(c) for c in certs]
        rows = entries(lv, vs, 0, n)
        table[n, R] = (lv, certs, vs, rows)
        for i, name, x, _ in rows:
            room[name] = min(room.get(name, (99, None)), (-lg(x) - B, (n, R, i)))
        i, name, eps, text = eps_max(lv, certs, 0, n)
        margin = 1 - eps * 2 ** B
        L0 = vs[0].L
        outside = F(comb(L0, 2) + L0, 2 ** (192 - B)) + F(1, 2 ** (256 - B))
        print('| %d | %d | %d | L%d %s | %.6f | %s | %s | %s | %s |' % (
            n, R, L0, i, name, -lg(eps), sci(margin), sci(outside), sci(margin / outside), text))
    print()
    print('## The least room of each entry over the 68 shapes, at the table\'s certificates')
    print()
    print('| entry | bits over 128 | at (n, R, level) |')
    print('|---|---|---|')
    for name, (bits, where) in room.items():
        print('| %s | %.4f | %s |' % (name, bits, where))
    print()
    print('## The table\'s certificates, level by level')
    print()
    print('| n | R | level | ℓ | t | D | logN | e | s | A | L | log2 exc | m | fold | query | '
          'batch | ood | gamma |')
    print('|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|')
    for n, R in SHAPES:
        lv, certs, vs, rows = table[n, R]
        for i, (l, c, v) in enumerate(zip(lv, certs, vs)):
            bits = {name: '%.2f' % -lg(x) for j, name, x, _ in rows if j == i}
            print('| %d | %d | %d | %d | %d | %d | %d | %d | %d | %d | %d | %.2f | %d | %s |' % (
                n, R, i, l.fold, l.t, c[0], c[1], c[2], c[3], v.A, v.L, log2(v.exc), v.m,
                ' | '.join(bits.get(k, '') for k in ['fold', 'query', 'batch', 'ood', 'gamma'])))


# leanVM's table, by the same logic


def leanvm():
    sys.path.insert(0, os.path.join(HERE, '..', 'whir-params'))
    import est  # noqa: E402
    src = open(LEAN_DEPLOYED).read()
    i = src.index('def certTable')
    body = src[src.index(':=', i) + 2:src.index(']]]', i) + 3]
    table = ast.literal_eval(re.sub(r'--[^\n]*', '', body).strip())
    max_claims = lean_nat(open(LEAN_PARAMS).read(), 'maxStackedClaims')
    unit = F(1, 2 ** B)
    bad = 0
    for R in range(1, 5):
        for mu in range(16, 31):
            lv = est.ladder(mu, R)
            deployed = table[R - 1][mu - 16]
            # A leanVM level as a level here: the degree `2^κ - 1`, the block length `2^(κ + R)`,
            # and `κ` for `logLaneLen + 1`.
            mine = []
            for l in lv:
                x = Level(l['fold'], l['R'], l['t'], l['kappa'], 0, 0, 0)
                x.D, x.log_lane_len = 2 ** l['kappa'] - 1, l['kappa'] - 1
                mine.append(x)
            vs = []
            for l, c in zip(lv, deployed):
                v, w = Vals((2 ** c[0] - 1, c[0] + c[1], c[2], c[3])), est.vals(c)
                assert (v.n, v.D, v.A, v.exc, v.L, v.ok) == \
                    (w['n'], w['D'], w['A'], w['exc'], w['L'], w['ok'])
                assert c[0] == l['kappa'] and c[1] == l['R']
                vs.append(v)
            # `shapeOK`, as `Deployed.lean` writes it.
            ok = all(v.ok and l['fold'] >= 1 for l, v in zip(lv, vs))
            for i, (l, v) in enumerate(zip(lv, vs)):
                t = l['t']
                ok &= (2 * v.L + 2 ** (l['fold'] - 1) * v.exc) * 2 ** B <= Q
                ok &= (v.A - 1) ** t * 2 ** (B - GRIND) <= v.n ** t
                if i + 1 < len(lv):
                    L1 = vs[i + 1].L
                    ok &= ((v.A - 1) ** t * Q + (t + 1) * L1 * v.n ** t) * 2 ** (B - GRIND) <= \
                        v.n ** t * Q
                    ok &= comb(L1, 2) * l['kappa'] * 2 ** B <= Q and l['kappa'] >= 1
            ok &= deployed[0][1] == R and lv[0]['fold'] == 6 and vs[0].L <= 2 ** 12
            ok &= (max_claims + 1) * vs[0].L <= 2 ** 64
            # The same through `entries`: leanVM has no `gamma`, and its level-0 entries differ.
            own = ('fold', 'ood', 'query', 'tail')
            same = all(x <= unit for _, name, x, _ in entries(mine, vs, 0, mu) if name in own)
            # The largest slacks are at least the deployed ones and pass too.
            greedy = certs_at(mine, unit)
            gv = [Vals(c) for c in greedy]
            above = all(g[2] >= c[2] and g[3] == c[3] for g, c in zip(greedy, deployed))
            gok = all(v.ok for v in gv) and \
                all(x <= unit for _, name, x, _ in entries(mine, gv, 0, mu) if name in own)
            good = ok and same and above and gok
            print(mu, R, 'ok' if good else 'DISAGREES', (ok, same, above, gok))
            bad += not good
    print('leanVM: %d of 60 shapes disagree with shapeOK_all' % bad)
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    if '--report' in sys.argv:
        report()
    elif '--leanvm' in sys.argv:
        leanvm()
    elif '--print' in sys.argv:
        print(table(None if '--no-lane' in sys.argv else 0))
    elif '--check' in sys.argv:
        if not os.path.exists(LEAN_TABLE) or open(LEAN_TABLE).read() != module():
            sys.exit('LeanVM/Pcs/Params/Table.lean is stale: run scripts/lean-pcs-params/gen.py')
    else:
        with open(LEAN_TABLE, 'w') as f:
            f.write(module())

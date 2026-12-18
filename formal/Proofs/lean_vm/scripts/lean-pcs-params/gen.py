# The levels' Johnson certificates of leanPCS's query table (`LeanPcs.queryTable`) and fold grinds
# (`LeanPcs.foldGrindingTable`), and the exact check that every verifier message of the
# round-by-round analysis is within `2^-securityBits`.
#
# leanPCS's opening is leanVM's WHIR opening, so a level's code is leanVM's: degree `2^κ - 1` on
# `2^(κ + R)` points, `κ` the variables left after the level's folds. Its certificate is leanVM's
# (`LeanVM.Protocol.Whir.Params.Cert`, `../whir-params/est.py`): `(κ, R, e, s)`, the slack
# `η = e / 2^22` and the bracket `s / 2^40 ≤ √ρ₋ ≤ (s + 1) / 2^40`, with the threshold `A = thrHi`,
# the exception count `exc = excHi` of ArkLib's Johnson line agreement and the list
# `L = jl n A (2^κ - 1)`.
#
# The entries of a shape, each a probability, `|E| = 2^192`, a ground message after its grind:
#
#   fold    level i     (2 L_i + exc_i) / |E| / 2^g_i, `g_i` the level's fold grind: the fold of the
#                       interleaved code, with no factor for its lanes
#   ood     level i + 1 C(L_(i+1), 2) κ_i / |E|, the out-of-domain point entering level `i + 1`
#   query   level i     (((A_i - 1) / n_i)^t_i + (t_i + 1) L_(i+1) / |E|) / 2^17, the last level
#                       without the list
#   tail    last level  2 / |E|
#   batch   level 0     L_0 / |E|, the batching of the claim and the out-of-domain claim
#   coord   level 0     (C(L_0, 2) + L_0) / |E|, a coordinate of the commitment's out-of-domain
#                       point: a collision of two members of the list, or a member fitting the value
#
# Every entry but a level's own query falls as its slack grows, and the query entry rises. So the
# largest slacks whose query entries are within the target, taken from the last level to the first
# (`certs_of`), are the largest that certificates within the target can have.
#
# Untrusted: the kernel checks the table (`LeanVM.Pcs.Params.Check`'s `pcsShapeOK_all`). Run from
# this directory:
#   python3 -I gen.py              writes `LeanVM/Pcs/Params/Table.lean`
#   python3 -I gen.py --check      fails if `Table.lean` is not what it would write
#   python3 -I gen.py --report     every shape's entries in bits and the least margins, as Markdown
#   python3 -I gen.py --report --lanes   the same with the fold entry `(2 L + 2^(ℓ-1) exc) / |E|`
import ast
import os
import re
import sys
from fractions import Fraction as F
from math import comb, log2

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'whir-params'))
import est  # noqa: E402

REPO = os.path.join(HERE, '..', '..', '..', '..', '..')
LEAN_PCS = os.path.join(REPO, 'formal', 'Spec', 'Schemes', 'LeanPcsVerifier.lean')
LEAN_PARAMS = os.path.join(REPO, 'formal', 'Spec', 'Verifier', 'Parameters.lean')
LEAN_TABLE = os.path.join(HERE, '..', '..', 'LeanVM', 'Pcs', 'Params', 'Table.lean')
RUST_PCS = os.path.join(REPO, 'crates', 'lean_pcs', 'verifier', 'src', 'params.rs')
RUST_WHIR = os.path.join(REPO, 'crates', 'verifier', 'src', 'whir.rs')

Q = 2 ** 192  # `|E|`


# The sources


def lean_nat(src, name):
    return int(re.search(r'def %s : Nat := (\d+)' % name, src).group(1))


def lean_table(src, name):
    i = src.index('def ' + name)
    return ast.literal_eval(src[src.index(':=', i) + 2:src.index(']]]', i) + 3].strip())


def rust_const(src, name):
    return int(re.search(r'const %s: \w+ = (\d+);' % name, src).group(1))


def rust_table(src, name):
    i = src.index('const ' + name)
    body = src[src.index('] = [', i) + 4:src.index('\n];', i) + 2]
    return ast.literal_eval(body.replace('&', ''))


def read_sources():
    """The constants and the tables of the Lean statement, checked against the Rust."""
    pcs, par = open(LEAN_PCS).read(), open(LEAN_PARAMS).read()
    c = {k: lean_nat(par, k) for k in [
        'initialFold', 'subsequentFold', 'initialReduction', 'subsequentReduction',
        'residualMaxLog', 'queryGrindingBits']}
    for k in ['minVariables', 'maxVariables', 'securityBits']:
        c[k] = lean_nat(pcs, k)
    queries, grinds = lean_table(pcs, 'queryTable'), lean_table(pcs, 'foldGrindingTable')
    rp, rw = open(RUST_PCS).read(), open(RUST_WHIR).read()
    r = dict(initialFold=rust_const(rw, 'INITIAL_FOLDING_FACTOR'),
             subsequentFold=rust_const(rw, 'SUBSEQUENT_FOLDING_FACTOR'),
             initialReduction=rust_const(rw, 'RS_DOMAIN_INITIAL_REDUCTION_FACTOR'),
             subsequentReduction=rust_const(rw, 'RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR'),
             residualMaxLog=rust_const(rw, 'RESIDUAL_MAX_LOG'),
             queryGrindingBits=rust_const(rw, 'QUERY_GRINDING_BITS'),
             minVariables=rust_const(rp, 'MIN_VARIABLES'),
             maxVariables=rust_const(rp, 'MAX_VARIABLES'),
             securityBits=rust_const(rp, 'SECURITY_BITS'))
    assert r == c, (r, c)
    assert (rust_const(rw, 'MIN_LOG_INV_RATE'), rust_const(rw, 'MAX_LOG_INV_RATE')) == (1, 4)
    assert rust_table(rp, 'WHIR_QUERIES') == queries, 'WHIR_QUERIES is not queryTable'
    assert rust_table(rp, 'WHIR_FOLD_GRINDING') == grinds, \
        'WHIR_FOLD_GRINDING is not foldGrindingTable'
    return c, queries, grinds


C, QT, FG = read_sources()
B = C['securityBits']
GRIND = C['queryGrindingBits']
MINV, MAXV = C['minVariables'], C['maxVariables']
SHAPES = [(n, R) for R in range(1, 5) for n in range(MINV, MAXV + 1)]
TARGET = F(1, 2 ** B)


# The ladder


def levels_from(fuel, rem, pf, pr, red):
    """`LeanVM.Parameters.Whir.levelsFrom`."""
    if fuel == 0 or rem <= C['residualMaxLog']:
        return []
    rate = pr + pf - red
    fold = min(C['subsequentFold'], rem)
    return [(fold, rate)] + levels_from(fuel - 1, rem - fold, fold, rate, C['subsequentReduction'])


def ladder(n, R):
    """`LeanPcs.ladder n R` at a valid shape: per level its fold, rate exponent, queries, fold
    grind and `κ`, the variables left after its folds."""
    assert MINV <= n <= MAXV and 1 <= R <= 4
    f0 = C['initialFold']
    shape = [(f0, R)] + levels_from(n, n - f0, f0, R, C['initialReduction'])
    queries, grinds = QT[R - 1][n - MINV], FG[R - 1][n - MINV]
    assert len(shape) == len(queries) == len(grinds), (n, R)
    out, pre = [], 0
    for (f, r), t, g in zip(shape, queries, grinds):
        out.append(dict(fold=f, R=r, t=t, grind=g, kappa=n - pre - f))
        pre += f
    return out


# The entries


def query_entry(l, c, next_list):
    """A level's query message after its grind, with the next level's batching."""
    v = est.vals(c)
    p = F(v['A'] - 1, v['n']) ** l['t']
    if next_list is not None:
        p += F((l['t'] + 1) * next_list, Q)
    return p / 2 ** GRIND


def entries(lv, certs, lanes=False):
    """`(level, name, probability)` of every verifier message of a shape."""
    out = []
    for i, (l, c) in enumerate(zip(lv, certs)):
        v = est.vals(c)
        last = i + 1 == len(lv)
        nxt = None if last else est.vals(certs[i + 1])['L']
        factor = 2 ** (l['fold'] - 1) if lanes else 1
        out.append((i, 'fold', F(2 * v['L'] + factor * v['exc'], Q) / 2 ** l['grind']))
        if not last:
            out.append((i + 1, 'ood', F(comb(nxt, 2) * l['kappa'], Q)))
        out.append((i, 'query', query_entry(l, c, nxt)))
        if last:
            out.append((i, 'tail', F(2, Q)))
        if i == 0:
            out.append((0, 'batch', F(v['L'], Q)))
            out.append((0, 'coord', F(comb(v['L'], 2) + v['L'], Q)))
    return out


def certs_of(lv):
    """The certificates of a shape: from the last level to the first, the largest slack whose
    query entry is within the target."""
    certs, nxt = [None] * len(lv), None
    for i in reversed(range(len(lv))):
        k, R = lv[i]['kappa'], lv[i]['R']
        s = est.sqrtcert(k, R)
        e = 0
        for bit in reversed(range(22)):
            c = (k, R, e | 1 << bit, s)
            if est.vals(c)['ok'] and query_entry(lv[i], c, nxt) <= TARGET:
                e |= 1 << bit
        assert e > 0, (lv[i], 'no slack')
        certs[i] = (k, R, e, s)
        nxt = est.vals(certs[i])['L']
    return certs


def checked(n, R):
    """The ladder and the certificates of a shape, every check of `pcsShapeOK` asserted."""
    lv = ladder(n, R)
    certs = certs_of(lv)
    kprev = n
    for l, c in zip(lv, certs):
        v = est.vals(c)
        assert v['ok'] and c[0] + l['fold'] == kprev and c[0] + c[1] <= 64 and l['fold'] >= 1
        assert c[0] >= 1 and l['grind'] <= 16
        kprev = c[0]
    assert lv[0]['fold'] == C['initialFold'] and certs[0][1] == R
    assert est.vals(certs[0])['L'] <= 2 ** 11
    for i, name, x in entries(lv, certs):
        assert x <= TARGET, (n, R, i, name)
    return lv, certs


# The Lean table


def table():
    out = ['/-- The certificates `(κ, R, e, s)` of the levels of `ladder n logInvRate`, indexed by',
           '`logInvRate - 1`, then `n - minVariables`, then the level. -/',
           'noncomputable def pcsCertTable : List (List (List (Nat × Nat × Nat × Nat))) :=', '  [']
    for R in range(1, 5):
        out.append('    -- rate exponent %d, n from %d to %d' % (R, MINV, MAXV))
        out.append('    [')
        for n in range(MINV, MAXV + 1):
            cells = ['(%d, %d, %d, %d)' % c for c in checked(n, R)[1]]
            end = ',' if n < MAXV else ']' + (',' if R < 4 else ']')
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


# The report


def lg(x):
    return log2(x.numerator) - log2(x.denominator)


def report(lanes):
    worst = {}
    print('| n | R | queries | fold grinds | L_0 | least entry, bits | at | 1 - ε_max 2^%d |' % B)
    print('|---|---|---|---|---|---|---|---|')
    for n, R in SHAPES:
        lv, certs = checked(n, R)
        rows = entries(lv, certs, lanes)
        i, name, eps = max(rows, key=lambda r: r[2])
        for j, nm, x in rows:
            if nm not in worst or x > worst[nm][0]:
                worst[nm] = (x, n, R, j)
        print('| %d | %d | %s | %s | %d | %.7f | L%d %s | %.3e |' % (
            n, R, [l['t'] for l in lv], [l['grind'] for l in lv], est.vals(certs[0])['L'],
            -lg(eps), i, name, float(1 - eps * 2 ** B)))
    print()
    print('| entry | least bits | at (n, R, level) |')
    print('|---|---|---|')
    for name, (x, n, R, i) in worst.items():
        print('| %s | %.7f | (%d, %d, %d) |' % (name, -lg(x), n, R, i))


if __name__ == '__main__':
    if '--report' in sys.argv:
        report('--lanes' in sys.argv)
    elif '--check' in sys.argv:
        if not os.path.exists(LEAN_TABLE) or open(LEAN_TABLE).read() != MODULE % table():
            sys.exit('LeanVM/Pcs/Params/Table.lean is stale: run scripts/lean-pcs-params/gen.py')
    else:
        with open(LEAN_TABLE, 'w') as f:
            f.write(MODULE % table())

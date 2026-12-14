# The WHIR ladder and the round-by-round groups of a level, as `LeanVM.Protocol.Whir.Params`
# checks them, in exact integers. `gen.py` reads it.
import ast
import os
import re
from fractions import Fraction as F
from math import comb, isqrt, log2

HERE = os.path.dirname(os.path.abspath(__file__))
STATEMENT = os.path.join(HERE, '..', '..', '..', '..', 'Spec', 'Verifier', 'Parameters.lean')


def query_table():
    """`queryTable` of `Spec/Verifier/Parameters.lean`."""
    src = open(STATEMENT).read()
    i = src.index('def queryTable')
    body = src[src.index(':=', i) + 2:src.index(']]]', i) + 3]
    return ast.literal_eval(re.sub(r'--[^\n]*', '', body).strip())


QT = query_table()


def levels_from(fuel, rem, pf, pr, red):
    if fuel == 0 or rem <= 5:
        return []
    rate = pr + pf - red
    fold = min(4, rem)
    return [(fold, rate)] + levels_from(fuel - 1, rem - fold, fold, rate, 1)


def ladder(mu, R):
    """`Whir.ladder mu R`: per level its fold, rate exponent, queries and `κ` after its folds."""
    g = [(6, R)] + levels_from(mu, mu - 6, 6, R, 3)
    q = QT[R - 1][mu - 16]
    assert len(g) == len(q)
    out, pre = [], 0
    for (f, r), t in zip(g, q):
        out.append(dict(fold=f, R=r, t=t, kappa=mu - pre - f))
        pre += f
    return out


S = 2 ** 40  # `sqrtDen`
N = 2 ** 22  # `slackDen`


def cd(a, b):
    return (a + b - 1) // b


def jl(n, a, r):
    """`LeanVM.Protocol.Whir.jl`."""
    return n * (a - r) // (a * a - n * r)


def sqrtcert(kappa, R):
    """The largest `s` with `s / 2^40 ≤ √ρ₋`."""
    n = 2 ** (kappa + R)
    D = 2 ** kappa - 1
    s = isqrt(D * S * S // n)
    while (s + 1) ** 2 * n <= D * S * S:
        s += 1
    while s * s * n > D * S * S:
        s -= 1
    return s


def vals(c):
    """`Cert`'s computed bounds and `Cert.OK`, with the level's list bound `jl n thrHi D`."""
    k, R, e, s = c
    n = 2 ** (k + R)
    D = 2 ** k - 1
    thrHi = cd(((s + 1) * N + e * S) * n, S * N)
    thrLo = cd((s * N + e * S) * n, S * N)
    mHi = max(cd((s + 1) * N, 2 * e * S), 3)
    muHi = cd((2 * mHi + 1) * S, 2 * s) - 1
    hHi = cd((2 * mHi + 1) ** 2 * n, 12 * D) - 1
    excNum = (max(2 * muHi - 1, 0) * hHi + max(n - D - 1, 0) * muHi) * (thrLo - D) + \
        (n - D) * (hHi + muHi + 4 * D * muHi * hHi)
    excHi = excNum // (thrLo - D) if thrLo > D else 0
    gap = n * D < thrHi * thrHi
    ok = (k >= 1 and R >= 1 and k + R <= 64 and e > 0 and s > 0 and s * s * n <= D * S * S
          and D * S * S <= (s + 1) ** 2 * n and ((s + 1) * N + e * S) * n <= thrHi * S * N
          and (thrLo - 1) * S * N < (s * N + e * S) * n and thrLo >= 1
          and (s + 1) * N <= mHi * 2 * e * S and mHi >= 3 and (2 * mHi + 1) * S <= 2 * (muHi + 1) * s
          and (2 * mHi + 1) ** 2 * n <= 12 * D * (hHi + 1) and D < thrLo
          and excNum < (excHi + 1) * (thrLo - D) and gap)
    return dict(n=n, D=D, A=thrHi, exc=excHi, L=jl(n, thrHi, D) if gap else 2 ** 192, ok=ok)


def lg(x):
    return log2(x.numerator) - log2(x.denominator) if x > 0 else -999


def groups(l, c, nxt):
    """A level's groups' errors: its fold rounds, and the next level's out-of-domain point and its
    query message with the next batching (a non-final level), or its queries and tail rounds (the
    final level); the query groups after the `17`-bit grind."""
    v = vals(c)
    n, t, f = v['n'], l['t'], l['fold']
    out = [('fold', F(2 * v['L'] + 2 ** (f - 1) * v['exc'], 2 ** 192))]
    p = F(v['A'] - 1, n) ** t
    if nxt is not None:
        L1 = vals(nxt)['L']
        out.append(('ood', F(comb(L1, 2) * c[0], 2 ** 192)))
        out.append(('query', (p + F((t + 1) * L1, 2 ** 192)) / 2 ** 17))
    else:
        out.append(('query', p / 2 ** 17))
        out.append(('tail', F(2, 2 ** 192)))
    return out


def level_bits(l, c, nxt):
    return min(-lg(x) for _, x in groups(l, c, nxt))

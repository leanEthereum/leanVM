"""A projection held fixed across many queries in fixed.md."""

from collections import Counter
from fractions import Fraction as F
from math import comb, isqrt, prod


def mul(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        a <<= 1
        if a >> 64:
            a ^= (1 << 64) + 27
        b >>= 1
    return out


def inv(a):
    b = a
    for _ in range(62):
        b = mul(mul(b, b), a)
    assert mul(mul(b, b), a) == 1
    return mul(b, b)


def rank(values):
    piv = {}
    for x in values:
        while x:
            t = x.bit_length()
            if t not in piv:
                piv[t] = x
                break
            x ^= piv[t]
    return len(piv)


def coefficients():
    """W_i(e_j), with rows up to 15 and columns up to 27."""
    c = [[1 << j for j in range(28)]]
    for i in range(1, 16):
        row = [mul(x, x) ^ x for x in c[-1]]
        a = inv(row[i])
        c.append([mul(a, x) for x in row])
        assert c[i][:i+1] == [0]*i + [1]
    return c


C = coefficients()


def profiles(k, values, pivots, dims):
    """Count functionals by upper bounds imposing only the dependencies."""
    if k > 6:
        yield 2**(64-rank(values))-1, tuple(dims)
        return
    i = 16-k
    yield from profiles(k+1, values, pivots+[i], dims+[len(pivots)+1])
    for mask in range(1 << len(pivots)):
        arr = C[i].copy()
        for t, j in enumerate(pivots):
            if (mask >> t) & 1:
                arr = [u ^ v for u, v in zip(arr, C[j])]
        yield from profiles(k+1, values+arr, pivots, dims+[len(pivots)])


def prefix(d):
    """Upper bound on E[sqrt(2^depth)] before dividing by 64."""
    chances = [F(1)] + [min(F(1), F(128, 127*2**r)) for r in d] + [F(0)]
    assert all(x >= y for x, y in zip(chances, chances[1:]))
    a = F(1414214, 10**6)
    assert a**2 > 2
    return sum((x-y)*2**(j//2)*a**(j%2)
               for j, (x, y) in enumerate(zip(chances, chances[1:]), 1))


def ceil_sqrt(x):
    """Round up the square root to a multiple of 2^-256."""
    return F(1 + isqrt((x.numerator << 512)//x.denominator), 1 << 256)


def check():
    counts = Counter()
    for n, d in profiles(1, [1], [], []):
        if n:
            counts[d] += n
    assert len(counts) == 57
    repeat = F(comb(57, 2), 2**24-2**17)
    table = [(n, prefix(d)/64) for d, n in counts.items()]
    for name, rows, lower in [
        ("unit", [(2**63, F(1, 64))], 26),
        ("any", [(2**63, F(1, 64))] + table, 46),
    ]:
        cost = {t: prod(range(1, t, 2))*sum(n*x**t for n, x in rows)
                for t in range(lower, 59, 2)}
        for t in range(lower+1, 58, 2):
            cost[t] = ceil_sqrt(cost[t-1]*cost[t+1]) if name == "any" else F(0)
        total = F(0)
        for t in range(57, lower-1, -1):
            total += comb(57, t)*cost[t]/(1-repeat)
            bits = {"unit": {28: 3, 30: 10, 38: 40}, "any": {48: 4, 50: 10, 56: 33}}
            if t in bits[name]:
                assert total < F(1, 2**bits[name][t])
                print(name, t, "loss in units of 2^-40 at most", (total*2**40).__ceil__())


if __name__ == "__main__":
    check()

"""Pack estimates using all active labels. Only public parameters enter this calculation."""

from functools import cache
from math import comb

from quadratic import distance


def weights(n, j):
    """Certified number of negative signs when at least a given number of tests are available."""
    w = [0] + [distance(j, s, 162, n) for s in range(1, 13)]
    # For support one, test independence of at most 144 low entries.
    for b in range(5 if n == 9 else 4):
        for r in range(1, 4):
            l = (j-b)//r
            charge = (153+r-1)//r + 2
            w[1] = max(w[1], distance(l, 1, charge, n << b) << (j-b-l))
    assert min(w) >= 0 and max(w) <= (n << j)//2
    return [min(w[h]*a//min(h, a) for h in range(1, 13))
            for a in range(1, 13)]


def parameters():
    """Collision threshold, cost per constrained label and exponent for a bad dual coefficient."""
    for h in range(8, 21):
        x = next(i for i in range(1, 1001) if i**h * 2**15 >= 1000**h)
        assert 2**(1280-62) + 2**h + 2**(1280-33) < 2**(1280-32)
        yield x*4, 16, 192*(h-7)-16
    for d in range(9, 32, 2):
        for p in range(3, 24, 2):
            l = 1
            while p**l * 2**(l*(d+1)) <= 100**l * 2**1606:
                l += 1
            codim = (2**6 * 100**l // p**l).bit_length()-1
            rank = 1280 - 2*codim
            cost = 9 + d*(192-d)
            exponent = (192-2*d)*rank-cost
            if exponent > 0:
                yield 40*p+125, cost, exponent


def savings(n, k):
    """Lower bounds on the negative binary logarithm before counting the support."""
    N = n << (k-1)
    assert N % 512 == 0
    w = [0] + weights(n, k-1)

    @cache
    def score(x, a):
        # Round the mean upwards, then bound its 512th power.
        m = 2**24 - (4000-x)*w[a]*2**24//(4000*N)
        return (24*512 - (m**512 - 1).bit_length())*(N//512)

    ans = [0]*13
    for x, cost, exponent in parameters():
        for b in range(1, 13):
            joint = min(score(x, b-t)+t*exponent for t in range(b+1))-b*cost
            for s in range(b, 13):
                raw = min(score(x, s-b+1), joint)
                ans[s] = max(ans[s], raw-b-comb(s, b).bit_length()-2)
    return [v << max(0, 15-k) for v in ans]

"""Binary characters with a shared row space and varying support across labels."""

from functools import cache
from math import comb

from quadratic import count, distance, loss


def shifted_count(u, right):
    """Pay for the top support after subtracting half the rank of the shared rows."""
    return max(480*s + (comb(12, s)-1).bit_length() + count(u+1056*s, right)
               for s in range(13) if 1056*s <= u)


def envelope(n):
    """A concave lower bound on code weight in terms of the number of active labels."""
    vals = ([0, 4720, 7738, 9517] + [10071]*9 if n == 15 else
            [0, 9440, 16447, 20137, 22025, 22811, 23210, 23292,
             23348, 23395, 23421, 23421, 23421])
    j = (n-7)//2
    assert vals[1] <= distance(j, 1, 79, 128) << (n-7-j)
    assert all(vals[s] <= distance(n, s, 160) for s in range(2, 13))
    assert all(vals[i] <= vals[i+1] for i in range(12))
    assert all(2*vals[i] >= vals[i-1]+vals[i+1] for i in range(1, 12))
    return vals


scale = 2**20
unit = 64
maximum = 32*192//unit


def hits(miss, miss_bound, core_cost, small, stars):
    """Lower bounds on the mean hit probabilities at the two parities of one label."""
    low = [0] + [scale]*maximum
    full = [0] + [scale]*maximum
    for e in range(37):
        for f in range(e, 121):
            for x in stars(9, e):
                for y in stars(16, f):
                    if y and e and not x:
                        continue
                    price = min(core_cost(e)-192, small(120, f))
                    if x:
                        price = min(price, 10*192+4)
                    if y:
                        price = min(price, 192+4)
                    assert (price == 0) == (f == 0)
                    for nonzero in [False, True]:
                        i = (price+192*nonzero+unit-1)//unit
                        for table, h, n, edges in ((low, 1-miss_bound(9, e, x), 9, 36),
                                                   (full, 1-miss_bound(16, f, y), 16, 120)):
                            if nonzero:
                                # The union of the two graphs contains every edge.
                                h = max(h, (1-miss[n][edges])/2)
                            table[i] = min(table[i], int(scale*h))
    for table in [low, full]:
        for i in reversed(range(maximum)):
            table[i] = min(table[i], table[i+1])
    return low, full


def min_weights(table, vals):
    """Minimum weighted sum over nonincreasing price lists at each total."""
    width = 12*maximum+1
    inf = 2**55
    prev = [[0]+[inf]*(width-1) for _ in table]
    for k in range(1, 13):
        current = [[inf]*width for _ in table]
        for i in reversed(range(maximum+1)):
            cost = (vals[k]-vals[k-1])*table[i]
            a, b = current[i], prev[i]
            for t in range(i, k*maximum+1):
                a[t] = b[t-i]+cost
            if i < maximum:
                c = current[i+1]
                for t in range(k*maximum+1):
                    if c[t] < a[t]:
                        a[t] = c[t]
        prev = current
    assert max(prev[0]) < inf
    return [v//scale for v in prev[0]]


@cache
def score(w, n):
    """Lower bound for minus the base two logarithm of the inverse rank mean."""
    size = 1 << n
    a = 2**24 - 2**24*2*w*511//(512*size)
    assert 0 < a <= 2**24
    return (24*4096 - (a**4096-1).bit_length()) * (size//4096)


def certificate(miss, miss_bound, core_cost, small, stars, limit, end, uncharged, classes):
    """Use two restrictions and both parities, allowing separate support sizes."""
    low, full = hits(miss, miss_bound, core_cost, small, stars)
    a, b = envelope(15), envelope(16)
    wide = min_weights(low, b)
    first = min_weights(low, a)
    second = min_weights(full, a)
    margins = []
    for t in range(1, 12*maximum+1):
        saving = 2*max(score(wide[t], 16), score(first[t], 15)+score(second[t], 15))
        bits = unit*t + 12*(5+maximum.bit_length())
        margins.append((limit(saving)-bits, t, bits, saving))
    print("minimum shared row margin and class", min(margins))
    assert uncharged >= 470 and min(margins)[0] >= 410
    assert classes*(end+1)*(loss(470)+len(margins)*loss(410))+loss(450) < loss(360)

"""Lower rank bounds from a partition of the queries and a degree bound."""

from fractions import Fraction as F

N = 2**24 - 2**17
groups = 260096
assert N == groups * 64
gap = F(4096-128)
for j in range(2, 57):
    gap *= 1-F(groups, N-j)
expect = 4096-gap
assert expect > F(2427206, 1000)
print("expected rank in thousandths at least", int(expect*1000))
for t, minimum in [(2400, 22580), (2428, 168)]:
    p = (expect-t+1)/(3648-t+1)
    print("rank", t, "success per million at least", int(p*10**6))
    assert p > F(minimum, 10**6) > F(1, 400000)

SCALE = 1 << 224


def loss(t):
    """An integer majorant on the probability of rank less than t, times SCALE."""
    row = [SCALE]*t+[0]*64
    for j in range(56, 1, -1):
        den = (N-j)<<23
        for r in range(128, min(t, 64*j+1)):
            # The 65 entries are still the old row, since r increases.
            last = row[r+64]
            if row[r] == last and all(x == last for x in row[r:r+64]):
                continue
            difference = [w-last for w in row[r:r+64]]
            mean = (64*(N-j)-groups*(4096-r))<<23
            moment = ((r+21-j)<<23)+N-r+2
            assert mean >= 0 and moment > 0
            best = SCALE*den
            # Every chosen slope gives a valid upper bound. Minimize over
            # several plausible slopes without assuming an optimal one.
            slopes = {0}
            slope = 0
            for i in range(63, -1, -1):
                slope = max(slope, (difference[i]+63-i)//(64-i))
                if i <= 15:
                    slopes.add(slope)
            for slope in slopes:
                price = 0
                v = slope*64
                for i, x in enumerate(difference):
                    if x > v:
                        price = max(price, (x-v)<<i)
                    v -= slope
                best = min(best, slope*mean+price*moment)
            row[r] = min(SCALE, last+(best+den-1)//den)
    return row[128]


if __name__ == "__main__":
    for threshold, bits in [(949, 128), (1280, 69), (1536, 40)]:
        value = loss(threshold)
        assert value < (SCALE >> bits)
        print("threshold", threshold, "failure bits", 224-(value-1).bit_length())

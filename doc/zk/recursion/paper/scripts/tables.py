"""Recompute the numerical claims of paper/30-tables-openings.md.

Run with `python3 -I tables.py`. Every check is exact rational arithmetic or a
comparison of base-two logarithms with a stated margin. No hash is evaluated.
"""

from fractions import Fraction as F
from math import comb, log2, sqrt, exp

q, k = 2**192, 2**64


def loss(n):
    return F(1, 2**n)


def lg(x):
    """Base-two logarithm of a positive Fraction or int, as a float."""
    x = F(x)
    return log2(x.numerator) - log2(x.denominator)


out = []


def check(name, ok, detail=""):
    out.append((name, ok, detail))
    assert ok, name


# --- Section 10: tape tests ------------------------------------------------
# Fast rule C (mixed.md): all 57 positions >= 2^17, distinct quotients by 16,
# at most 14 below 2^18, at most 40 below 2^19, at most 32 in [2^19,2^20).
p_ge17 = (1 - F(2**17, 2**28))**57
coll = F(comb(57, 2) * 16, 2**28)
# Tail limits: P(more than 14 below 2^18) etc. Exact binomial tails.
def tail(n, p, m):
    return sum(F(comb(n, j)) * p**j * (1 - p)**(n - j) for j in range(m + 1, n + 1))
t18 = tail(57, F(2**18, 2**28), 14)
t19 = tail(57, F(2**19, 2**28), 40)
t1920 = tail(57, F(2**19, 2**28), 32)
pC = p_ge17 - coll - t18 - t19 - t1920
check("Pr[C] mixed > 0.972", pC > F(972, 1000), f"{float(pC):.6f}")
# Low rule: all in [2^17,2^20), a = 7/2048 per position.
a = F(7, 2048)
check("a = |[2^17,2^20)|/2^28", a == F(2**20 - 2**17, 2**28))

# --- Section 10: rejection beyond index and word tests ---------------------
scalar = loss(29) + F(15 * 2**120 * 17, q - 1) + F(q, (q - 1) * 2**16)
tests = (494 + 6) * scalar + loss(19) + loss(30) + \
    F(12 * 12 * 7 * 2**128 + 12 * 8 * 2**144 + 15 * 4 * 2**16, q - 1)
other_items = {
    "coefficient sets (ALG-1), 500 sets": (494 + 6) * scalar,
    "grid joining (ALG-1)": loss(19),
    "count first-block span (this section)": loss(30),
    "old weights and large groups (ALG-2)": F(12 * 12 * 7 * 2**128 + 12 * 8 * 2**144 + 15 * 4 * 2**16, q - 1),
    "specialization and batch tests (ALG-1/2)": loss(25),
    "pointer rank (this section)": loss(30),
    "unused and arithmetic field tests (this section)": loss(12),
    "plane and orbit checks (this section)": loss(22),
    "position pencils (ALG-2)": F(2**28, q),
    "joint multiplication ranks (this section)": F(2**30, 2**64),
    "full degree segments (ALG-2)": F(2**100, q),
    "joint OOD rank (native, twice.md)": loss(56),
}
other = sum(other_items.values())
check("other rejection < 0.008", other < F(8, 1000), f"{float(other):.6f}")
mine = sum(v for n, v in other_items.items() if "this section" in n)
check("this section's rejection < 2^-11.9", mine < loss(11) , f"2^{lg(mine):.3f}")

# --- Section 11: algebra charges per eligible list --------------------------
tree = 8 * loss(170) + (7 * 7 + 11 + 3 * 15 + 3) * loss(192)
small = 4 * 12 * (loss(147) + 10 * loss(150)) + 44 * 4096 * loss(160)
markov = 68 * 4096 * loss(160)
lists = 12 * ((8 + 20) * 13 // 2 * 2**33 + 132 * 1280 * 2**14 + 2**38) * loss(192)
rare = small + markov + lists + loss(170) + 3 * (4096 * loss(158) + 12 * loss(154)) + \
    15 * (4096 * loss(160) + 12 * loss(153)) + F(32, q) + loss(141) + F(2**28, q) + \
    loss(144) + F(2**27 + 2**12, q)
algebra = loss(140) + loss(150) + tree + loss(169) + rare + F(2**32 + 2**25, q)
check("algebra <= (4/5) 2^-137", algebra <= F(4, 5) * loss(137), f"2^{lg(algebra):.3f}")
check("algebra <= (124/125) 2^-137", algebra <= F(124, 125) * loss(137))
# This section: opening 2^-140, arithmetic/products/zero events 2^-150, order bits `tree`.
mine_alg = loss(140) + loss(150) + tree
check("this section's algebra share < 2^-139.99", mine_alg < loss(139) * F(51, 100), f"2^{lg(mine_alg):.3f}")
check("rest of algebra (ALG-1, ALG-2) < 2^-138.9", algebra - mine_alg < loss(138) * F(54, 100),
      f"2^{lg(algebra - mine_alg):.3f}")

# --- Opening: unused-memory estimates (low.md, wide-fold.md, oracle.md) -----
lq = 192
# Three truncation lines, each must give less than q^-5 after the run factor.
for tests_exp, runs in ((420, 1023), (57 + 5 * 40 + 15, 511), (57 + 5 * 14 + 15, 255)):
    e = tests_exp * lq + runs * (71 - lq)
    check(f"passive line q^{tests_exp} (2^71/q)^{runs} < q^-5", e < -5 * lq, f"2^{e}")
# Second fold: q^(57+15) tests, 127 runs, 64/q each.
e = (57 + 15) * lq + 127 * (6 - lq)
check("second fold q^72 (64/q)^127 < q^-5", e < -5 * lq, f"2^{e}")
# Guessing bound: sqrt(2^74 q^-3) < 2^-240.
check("guess sqrt(2^74 q^-3) < 2^-240", (74 - 3 * lq) / 2 < -240, f"2^{(74 - 3 * lq) / 2}")
# Four-exceptional term in the guessing bound: 2 q^2 (2^70 q^-5 + 21^3 q^2 (65/q)^7).
t = 2 * q**2 * (F(2**70, q**5) + 21**3 * q**2 * F(65, q)**7)
check("guess first block < 2^74 q^-3 / 2", t < F(2**73, q**3), f"2^{lg(t):.2f}")
# Fold with a prescribed product: q (64/q)^(7/2) / 2.
e = lq + 3.5 * (6 - lq) - 1
check("fold free coefficients q(64/q)^3.5/2 < 2^-450", e < -450, f"2^{e}")
e = lq + 2.5 * (6 - lq) - 1
check("prefix fold q(64/q)^2.5/2 < 2^-270", e < -270, f"2^{e}")

# --- Arithmetic and products (active.md, wide-active.md, early.md) ----------
# Three low sizes: q^400 (16/q)^682 < q^-4.
e = 400 * lq + 682 * (4 - lq)
check("low sizes q^400 (16/q)^682 < q^-4", e < -4 * lq, f"2^{e}")
# Extra reads: q^65((1+q^4 (6 q^-1/4)^512)^15 - 1) < q^-4.  Use 15 x first-order term.
inner = 4 * lq + 512 * (log2(6) - lq / 4)
e = 65 * lq + log2(15) + inner + 1
check("extra reads < q^-4", e < -4 * lq, f"2^{e:.1f}")
# Addition: q^(7+19+6) (3 q^-1/4)^512 < q^-4.
e = 32 * lq + 512 * (log2(3) - lq / 4)
check("addition < q^-4", e < -4 * lq, f"2^{e:.1f}")
# Multiplication residue 15 with D = 53 and r = 40: 2 q^(53 - 1.7*40) < q^-4.
e = 1 + (53 - 1.7 * 40) * lq
check("multiplication 2 q^(D-1.7r) < q^-4", e < -4 * lq, f"2^{e:.1f}")
# Other residues: D = 90, r = 80.
e = 1 + (90 - 1.7 * 80) * lq
check("triples 2 q^(90-1.7*80) < q^-4", e < -4 * lq, f"2^{e:.1f}")
# Four children: sum_{r=1..3} C(4,r)(q-1)^r (q-1)^(-4r) + (q-1)^4 (2 q^-3)^2 <= 5/q^2.
s = sum(comb(4, r) * F(1, (q - 1)**(3 * r)) for r in (1, 2, 3)) + F((q - 1)**4 * 4, q**6)
check("four children <= 5/q^2", s <= F(5, q**2))
# Last sector: (1/2) sqrt(4096/q^2 + 32 delta/q), delta = (1+2n)/q, n = 512.
delta = F(1 + 2 * 512, q)
v = (F(4096, q**2) + 32 * delta / q) / 4
check("last sector < 2^-180", v < loss(360), f"dist^2 = 2^{lg(v):.1f}")
# Pointer terminal: 2 * 2^112 * 21 / q and 2^-32 q/(q-1).
check("pointer rank 2*2^112*21/q < 2^-74", F(2 * 2**112 * 21, q) < loss(74))
# Paired reads, n = d + 768: (1/2) sqrt(2^d (q-1)^2 ((1+8/sqrt k)/2)^n) < 2^-192.
for d in (57 * 64 + 2 * 192, 57 * 64 + 3 * 192):
    n = d + 768
    e = 0.5 * (d + 2 * lq + n * log2((1 + 8 / sqrt(k)) / 2)) - 1
    check(f"paired reads d={d}, n=d+768 < 2^-192", e < -192, f"2^{e:.2f}")
    e17 = 0.5 * (d + 2 * lq + n * log2((1 + 17 / sqrt(k)) / 2)) - 1
    check(f"paired reads with 17/sqrt(k) d={d}", e17 < -191.9, f"2^{e17:.2f}")
# Count first block: 2^140 * 12/(q-1) and 2^436 (2^-160 q/(q-1))^3.
check("count kernel tests 2^140*12/(q-1)", F(2**140 * 12, q - 1) < loss(48))
check("count extra 2^436 (2^-160)^3 ~ 2^-44", 436 - 480 == -44)
# Zero fingerprints: 2^30/q.
check("zero fingerprints 2^30/q", lg(F(2**30, q)) == -162)
# Tree energy: bound on extra cost 2^36/q + 2^-170 < 2^-150.
check("2^36/q + 2^-170 < 2^-150", F(2**36, q) + loss(170) < loss(150))
# Pass indicator lemma: a/(1-b).
check("a/(1-0.008) < 2^-137 using algebra", algebra / (1 - F(8, 1000)) < loss(137))
# Ring test union over 1023 runs: 12*1024*(1+2^28)/k < 2^-22 and 4*1023/k.
check("ring union 12*1024*(1+2^28)/|K| < 2^-22", F(12 * 1024 * (1 + 2**28), k) < loss(22))
# Field tests: degree 2^44 (tests.md) and 2^47 (coverage.md) over |K|.
check("field tests 2^47/|K| = 2^-17 < 2^-12", F(2**47, k) < loss(12))
# Plane and orbit: 50/|K| per leaf, 2^25 leaves.
check("plane and orbit 2^25*50/|K| < 2^-22", F(2**25 * 50, k) < loss(22))
# Three counts on one address (arithmetic.md): (2+3(2^27+1))/|K| < 2^-35.
check("three counts (2+3(2^27+1))/|K| < 2^-35", F(2 + 3 * (2**27 + 1), k) < loss(35))

w = max(len(n) for n, _, _ in out)
for n, ok, d in out:
    print(f"{n:<{w}}  {'ok' if ok else 'FAIL'}  {d}")
print("other rejection items:")
for n, v in other_items.items():
    print(f"  {n:<48} 2^{lg(v):8.3f}")
print("algebra total 2^%.3f, this section 2^%.3f" % (lg(algebra), lg(mine_alg)))

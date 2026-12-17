"""Numeric checks of section 32 (order bits).

Recomputes, with exact rational arithmetic (logs only for printing):
  - the per-interval savings table of the ten-block comparison (Lemma 32.9),
  - the energy induction product (Theorem 32.10) for both pair estimates (8/sqrt k, 17/sqrt k)
    and both larger-interval constants ((n+5)/k derived in section 32, (2n+5)/k of tree-energy.md),
  - the placement fits of the ten blocks,
  - the product-only groups (Lemma 32.7) at n = d + 768, against the stated figures
    2^-192.99999 (8/sqrt k) and 2^-192.9999 (17/sqrt k),
  - the first-block span test (Lemma 32.12) and its failure probability,
  - the pointer collision bound and the eight-sum comparison of the dereference sector (32.14, 32.15),
  - the pair tests (Definition 32.2) over all designated cells.
Run: python3 -I order_bits.py
"""

from fractions import Fraction as F
from itertools import combinations
from math import comb, log2

k, q, B = 2**64, 2**192, 2**16
SQK = 2**32  # sqrt(k)


def lg(x):
    x = F(x)
    return log2(x.numerator) - log2(x.denominator)


def check(name, cond, val=""):
    print(("ok  " if cond else "FAIL"), name, val)
    assert cond


# ---------------------------------------------------------------- pair energies (Lemma 32.5)
def pair_excess(n, c):
    """Bound on E J - 1 for the product pair of n independent tested pairs, Weil constant c."""
    rho = (1 + F(c, SQK)) / 2
    return (q - 1) ** 2 * rho**n


for c in (8, 17):
    check(f"[c={c}] 768 pairs: E J - 1 < 2^-383", pair_excess(768, c) < F(1, 2**383), f"2^{lg(pair_excess(768, c)):.3f}")
    check(f"[c={c}] 512 pairs: E J - 1 < 2^-127", pair_excess(512, c) < F(1, 2**127), f"2^{lg(pair_excess(512, c)):.3f}")
    e0 = 2**4224 * pair_excess(5056, c)
    check(f"[c={c}] base block, d=4224, n=5056: E E0 - 1 < 2^-383", e0 < F(1, 2**383), f"2^{lg(e0):.3f}")

# ---------------------------------------------------------------- product-only groups (Lemma 32.6)
# Lemma 32.7 at n = d + 768: TV <= (1/2) (2^d ((q-1)^2 - 1) rho^n)^(1/2). Since 2^d rho^(d+768) = (1 + c/sqrt k)^d rho^768
# increases with d, the largest d = 4224 is the worst case. Stated figures: below 2^-192.99999 with 8/sqrt(k) (different
# words, the current placement), below 2^-192.9999 with 17/sqrt(k) (equal words).
STATED = {8: -192.99999, 17: -192.9999}
for c in (8, 17):
    check(f"[c={c}] the bound increases with d (2 rho > 1)", 2 * (1 + F(c, SQK)) / 2 > 1)
    for d in (576, 3648 + 384, 3648 + 576):
        n = d + 768
        tv2 = F(1, 4) * 2**d * ((q - 1) ** 2 - 1) * ((1 + F(c, SQK)) / 2) ** n  # TV^2 bound
        e = lg(tv2) / 2
        check(f"[c={c}] product-only group d={d}, n={n}: TV < 2^{STATED[c]}", e < STATED[c], f"2^{e:.7f}")
        if c == 17 and d >= 4032:
            check(f"[c=17] d={d}: not below 2^-192.99999", e > -192.99999, f"2^{e:.7f}")
check("4800 = 57*64 + 2*192 + 768", 4800 == 57 * 64 + 2 * 192 + 768)
check("4992 = 57*64 + 3*192 + 768", 4992 == 57 * 64 + 3 * 192 + 768)
check("1344 = 3*192 + 768", 1344 == 3 * 192 + 768)
check("5056 = 4096 + 3*320 >= 4224 + 768", 5056 == 4096 + 3 * 320 and 5056 >= 4224 + 768)

# ---------------------------------------------------------------- per-interval savings (Lemma 32.9)
# (s, n pairs, m intervals per child, multipliers per interval, claimed bits)
SMALL = [(4, 1, 800, 2, 790), (16, 2, 400, 6, 790), (64, 8, 100, 6, 790), (256, 32, 25, 6, 790), (1024, 56, 14, 6, 770)]


def gamma(s, n, variant):
    if s == 4:
        return (1 + F(2, k)) / 2
    extra = n + 5 if variant == "derived" else 2 * n + 5
    return F(1, 2**n) + F(extra, k)


print("savings per active child (bits): s, n, m, derived (n+5)/k, note (2n+5)/k, claimed")
for s, n, m, cells, bits in SMALL:
    a = -lg(gamma(s, n, "derived") ** m)
    b = -lg(gamma(s, n, "note") ** m)
    print(f"    {s:5d} {n:3d} {m:4d}  {a:9.3f}  {b:9.3f}  {bits}")
    check(f"s={s}: saving >= claimed {bits}", b >= bits)
    # fits: m intervals per child -> 4m intervals, plus a reserve run of 2048 rows at the end of the block
    check(f"s={s}: 4ms + 2048 <= B", 4 * m * s + 2048 <= B)
    if s > 4:
        check(f"s={s}: n pairs fill at most the first quarter", 2 * n <= s // 4)
        check(f"s={s}: multipliers fit after the first quarter", cells <= 3 * s // 4)
    else:
        check("s=4: one pair and two multipliers fill the interval", 2 * 1 + cells == 4)
check("s=4096: thirteen intervals in a block, 512 pairs per quarter", 13 * 4096 <= B and 2 * 512 == 4096 // 4)
check("s=16384: four intervals fill a block", 4 * 16384 == B)
check("reserve: 768 pairs fit in 2048 rows", 2 * 768 <= 2048)


def energy_total(c, variant):
    base = 1 + pair_excess(768, c)  # bounds E J of any block or reserve with >= 768 tested pairs
    small = 1 + pair_excess(512, c)  # bounds E J of a 512-pair quarter
    e = 1 + 2**4224 * pair_excess(5056, c)  # E E_0
    for s, n, m, cells, bits in SMALL:
        g = gamma(s, n, variant) ** m
        # Phi_j <= E J_new + E J_res * sum over nonempty active child sets of (q^2-1)^|C| g^|C|
        e *= base + base * ((1 + (q * q - 1) * g) ** 4 - 1)
    G = F(q, (q - 1) ** 2)
    # s = 4096: one block, three intervals per child, reserve of 768 pairs
    t = sum(comb(8, r) * (q - 1) ** r * G ** (3 * r) for r in range(1, 9))
    e *= base + base * small**24 * t
    # s = 16384: three blocks, omit per block a child with fewest nonzero sides
    t = F(0)
    for r in range(1, 9):
        for sup in combinations(range(8), r):
            rc = [sum(1 for x in sup if x // 2 == ch) for ch in range(4)]
            t += (q - 1) ** r * G ** (3 * (r - min(rc)))
    e *= base**3 + small**21 * t
    return e - 1


for c in (8, 17):
    for variant in ("derived", "note"):
        x = energy_total(c, variant)
        tv = lg(x) / 2 - 1
        check(f"[c={c}, {variant}] energy excess < 2^-360, TV < 2^-181", x < F(1, 2**360) and tv < -181,
              f"excess 2^{lg(x):.2f}, TV 2^{tv:.2f}")
check("3(r - floor(r/4)) >= r + 2 for 1 <= r <= 8", all(3 * (r - r // 4) >= r + 2 for r in range(1, 9)))

# designated cells per first selected column
pairs = 5056 + sum(4 * m * n + 768 for s, n, m, cells, bits in SMALL) + (12 * 1024 + 768) + 3 * 4 * 1024
mult = sum(4 * m * cells for s, n, m, cells, bits in SMALL)
print("designated pairs per first column", pairs, "multipliers", mult)

# ---------------------------------------------------------------- pair tests (Definition 32.2)
# per pair: O1 on both cells and three counts (6/k), O2 six orbit conditions on the first cell (6/k);
# per multiplier: O1 on two counts (2/k). All order pairs of the construction: fewer than 2^20.
torb = F(12 * 2**20 + 2 * 8 * mult, k)
check("pair tests over all designated cells < 2^-40", torb < F(1, 2**40), f"2^{lg(torb):.2f}")

# ---------------------------------------------------------------- first-block span (Lemma 32.12)
qq = q - 2  # odds are uniform on E minus {0,1}
stage1 = F(12 * 2**140, q)
lists = F(6 * 12 * 2**144, q)
stage2 = F(2**244, 1) * F(2**48, qq) ** 2
stage3 = F(2**48, 1) * F(2**48, qq)
tcnt = stage1 + lists + stage2 + stage3
check("span failure per column < 2^-41", tcnt < F(1, 2**41), f"2^{lg(tcnt):.2f}")
check("span failure for eight columns < 2^-38", 8 * tcnt < F(1, 2**38), f"2^{lg(8 * tcnt):.2f}")

# ---------------------------------------------------------------- pointer pair (Lemmas 32.14, 32.15)
n = 512
delta = F(1, 2**320) + F(2 * n, q) + F(4 * n, q)  # fiber collision, distinct products, designated zero leaves
check("pointer collision delta <= 3073/q", delta <= F(3073, q))
one_side_low = 2 * (F(4, (q - 1) ** 3) + F(6, (q - 1) ** 2) + F(4, (q - 1) ** 3))
side_sum = F(8 * (q - 1) ** 4, q**5) + F(6, (q - 1) ** 2) + F(8, (q - 1) ** 3)
total = one_side_low + side_sum**2 + 2 * 8 * delta / q
tv = lg(total) / 2 - 1
check("eight sums of the dereference sector: TV < 2^-185", tv < -185, f"2^{tv:.2f}")
old = F(4096, q * q) + 32 * F(1025, q) / q
check("section 30's form (1/2)(4096/q^2 + 32*1025/q^2)^(1/2) < 2^-185", lg(old) / 2 - 1 < -185, f"2^{lg(old) / 2 - 1:.2f}")
tptr = F(2 * 2**112 * 21, q) + F(2**160, q - 2)
check("pointer terminal rank test < 2^-31", tptr < F(1, 2**31), f"2^{lg(tptr):.2f}")

print("all checks passed")

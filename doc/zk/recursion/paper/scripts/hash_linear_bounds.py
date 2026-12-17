"""Recompute the rejection and charge bounds of paper/20-hash-linear.md.

Exact rational arithmetic. Every bound is an upper bound on an independent uniform tape at one
fixed eligible list of positions. Nothing here reads a call, a child or a private coin.
"""

from fractions import Fraction as F
from math import log2

q = 2**192
DEG = 22  # degree of a site weight in the ratios of one label: 18 pack bits and 4 instance bits


def lg(x):
    return log2(x.numerator) - log2(x.denominator) if x else float("-inf")


def split_set(s, a=None, b=120):
    """Lemma 3.6: s labels, a sites on one side of a free bit, b on the other, codimension c."""
    a = 192 * s - 104 if a is None else a
    c = 192 * s - min(a, 192 * s)
    first = F(2**a) * F(DEG, q - 2) ** s
    lists = s * F(2**b) * F(DEG, q - 2)
    last = F(2**c, 2**b) * F(q, q - 2)
    coupling = s * DEG * F(2, q)  # a ratio coordinate equal to 0 or 1
    return first + lists + last + coupling


one = split_set(1, a=88)
assert split_set(1, a=88) < F(1, 2**15)
bounds = {s: split_set(s) for s in (2, 12, 14, 15)}
bounds[1] = one
for s, x in sorted(bounds.items()):
    print(f"set with {s} labels: log2 bound {lg(x):.6f}")

# The kernel sets of R0 (Lemma 3.7): 2776 kernel tests, 120 toggled tests, 15 labels.
kernel = F(2**2776) * F(DEG, q - 2) ** 15 + 15 * F(2**120) * F(DEG, q - 2) + F(2**104, 2**120) * F(q, q - 2) + 15 * DEG * F(2, q)
print(f"R0 kernel set: log2 bound {lg(kernel):.6f}")

# The 494 sets of the plan, by label count (prototype/src/plan/joint.rs).
sets = {
    "R0 kernel sets (15 labels)": (120, kernel),
    "e' halves in R1 slot 0 (15)": (2, bounds[15]),
    "e' label 0 and bus, slots 1..15 (2)": (15, bounds[2]),
    "e all labels, slots 4..15 (15)": (12, bounds[15]),
    "left slot 0, bus and opening (2)": (2, bounds[2]),
    "left matched, labels 1..12 (12)": (61, bounds[12]),
    "right matched, all labels (15)": (61, bounds[15]),
    "bus copies (1)": (24, bounds[1]),
    "growth, labels 1..12 (12)": (197, bounds[12]),
}
assert sum(n for n, _ in sets.values()) == 494
total = sum(n * x for n, x in sets.values())
projected = 2 * bounds[15]  # two orientation tests, Lemma 3.8, given H
gap1 = 3 * bounds[14]  # the three main-slot tests added by the repair of GAP 1
grid = F(1, 2**19) + bounds[15]  # the notes' grid allowance, not re-derived here
print(f"494 sets: {float(total):.6f}")
print(f"projected tests: {float(projected):.3e}, repair tests: {float(gap1):.3e}, grid (cited): {float(grid):.3e}")
rejection = total + projected + gap1 + grid
print(f"rejection by the tests of this section at most {float(rejection):.6f}")
assert rejection < F(8, 1000)

# Untested polynomial conditions charged in distance (Section 4.3).
charges = {
    "Y minors, 12 labels of order 200, entry degree 4": 12 * 200 * 4,
    "table minor, one column of degree 8": 8,
    "opening minor, order 77, entry degree below 64": 77 * 64,
    "bus minor, order 8, entry degree below 4": 8 * 4,
    "Q_x(e), Q_y(e), h_t(e) for t=1..11, s(e)": 10 + 14 + 11 * 14 + 16,
    "three two-edge determinants": 3 * 32,
    "ratio and difference conditions at pack bits 15 to 17": 4 * 6 + 2 * 6 + 8,
}
deg = sum(charges.values())
untested = F(deg, q)
print(f"untested degree sum {deg}, charge log2 {lg(untested):.3f}")
assert untested < F(1, 2**170)

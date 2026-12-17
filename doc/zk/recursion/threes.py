"""Rank from disjoint bases and the cost of three-point supports."""

from fractions import Fraction as F
from math import comb, prod


N = 2**24 - 2**17
M, D = N//64, 12288
bases = M//3
assert bases == 86698 and M == 3*bases + 2
mean = D - (D-128)*prod(1-F(bases, N-j) for j in range(2,57))
print("rank in millionths at least", int(mean*10**6))
assert mean > F(3163649, 1000)
for target in (3150, 3164):
    p = (mean+1-target)/(3649-target)
    print("rank at least", target, "per million at least", int(p*10**6))
assert N == 16646144
cubes = 2029117384
a = F(cubes, M*64**3)
roots = F(62*61, (N-1)*(N-2))
closed = F(126, M-2)*a
triples = comb(57,3)*(roots+closed)
print("three positions with good pairs, per million at most", (10**6*triples).__ceil__())
assert triples < F(422, 1000)
print("per bad pair, parts per trillion at most", (10**12*F(comb(57,2),comb(M,2))).__ceil__())

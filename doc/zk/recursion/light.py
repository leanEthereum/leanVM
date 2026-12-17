"""Additional private selection error when checking only the main duplex prefix."""

from fractions import Fraction as F

from twice import clean, delta, loss, r

cap = 2**480
# A prescribed noninitial input of the first tree or bytecode.
initial = 2**65 * loss(807)
# Two distinct targets at noninitial inputs in the second tree.
paired = 2**(6*192 + 2*28 + 4 + 3) * loss(1024+807)
# One old draw following a fresh output, at an input known before the last OOD draw.
pattern = clean + initial
assert pattern < loss(140)
single = pattern * 2**(26 + 33) * loss(575)
# Fresh window inputs allow direct restriction of output windows.
fresh = 2*r*clean
extra = cap*(initial+paired+single+fresh)
selection = extra + 18*delta + loss(1024)
for key, value in (("fresh", fresh), ("first", initial), ("two", paired), ("one", single)):
    print(key, "times 2^130 after cap", float(cap*value*2**130))
print("selection times 2^130",float(selection*2**130))
assert selection < loss(132)
assert selection + loss(134) + loss(137) + loss(170) + loss(512) + F(3,4)**1024 < loss(130)

# One-way bound on the shortfall of 57 accepted positions in 256 raw draws.
assert loss(11) + 56*loss(24) < loss(10)
assert 1024 * 2**256 * loss(10*200) == loss(1734)
# Prefix and full execution counts. The IV input is the tag and the program.
prefix = 33+17+269+5+1+22+51+8+12*43+29+32+6+24
assert prefix == 1013 and 1+prefix+10 == 1024
iv = (2**31+9)//136 + 1
assert iv+4*2**28+3*2**27 < 2**31
trees = 5*2**28 - 1 + 4*sum(2**d for d in range(23,28)) - 5
assert iv + trees + 1128 + 6*(2**25-1) < 2**32

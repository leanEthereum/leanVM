"""Bounds for private retries, including two trials at the same native permutation."""

from fractions import Fraction as F
from math import comb


def loss(bits):
    return F(1, 2**bits)


a = F(7, 2048)
r = a**57
p = r/4
assert p > loss(469)
assert 2**480*p/2 > 1024
# At most fourteen below 2^18, at most forty below 2^19, no repeated image.
first = sum(comb(57, i)*F(1, 7)**i*F(6, 7)**(57-i) for i in range(15, 58))
second = sum(comb(57, i)*F(3, 7)**i*F(4, 7)**(57-i) for i in range(41, 58))
same = F(comb(57, 2), 7*2**13)
position = 1 - first - second - same
print("position pass after restriction", float(position))
assert position > F(9, 10)
assert 180*loss(64) < loss(56)
# Collision charges before public tests. Forced outputs of one or two attempts.
n = 2**34
collision = (n*n*(loss(512)+loss(239))
             + 20*n*loss(239)/a**6
             + (2+2**29)*loss(256)
             + n*n*loss(1344))
marks = (n*a**6)**45
grind = (1-loss(17))**(2**15)
assert grind < F(4, 5)
# Split into 1024 blocks of length 2^15. Also e^(-256)<2^-360.
tail = 12*F(4, 5)**1024
# Include the direct observer for one retained and one unobserved trial.
m = 2**35
hidden = 32*m*m*loss(256) + m*2**28*loss(1344)
completion = 4*m*m*loss(1600)
clean = 16*(collision+marks+tail+hidden+completion)
old = {
    "after nonce": 9*64*loss(576)*a**6+2**33*loss(576)*a**54,
    "two returns": 2**132*loss(1152),
    "one return": 2**40*64*loss(576)*loss(192),
    "shared prefix": loss(384)*(loss(768)+loss(3072)+2**66*loss(512)
                                + (2**33*60*loss(256))**2),
}
for name, value in old.items():
    print(name, "relative times 2^140", float(value/p*2**140))
# One successful first trial costs at most twice its reference mass.
delta = clean + 2*sum(old.values())/p
print("clean times 2^140", float(clean*2**140))
print("delta times 2^140", float(delta*2**140))
print("selection times 2^135", float((18*delta+loss(1024))*2**135))
assert delta < loss(140)
assert 18*delta + loss(1024) < loss(135)
# One later change from the kept execution to a simulated first tree.
assert 32*m*m*loss(256)+m*2**28*loss(240) < loss(170)

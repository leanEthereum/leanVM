"""Integer checks in the estimates for normalized endpoint pairs. No hash data are used."""

from fractions import Fraction as F
from math import comb

def floor(x):
    return x.numerator // x.denominator

def bits(x):
    """A lower bound on minus log base two of one minus x."""
    assert F(0) <= x < 1
    return F(36, 25)*sum(x**i/i for i in range(1, 65))

# Select a rational v and a lower bound a/1000 on 1-log2(1 + 2^-v).
# The integers in the last column bound the roots from above in millionths.
choices = [
    (F(19,100), 91, 876606),
    (F(2,5), 186, 757859),
    (F(7,8), 372, 545254),
    (F(1), 414, 500000),
    (F(3,2), 563, 353554),
    (F(2), 678, 250000),
    (F(12,5), 749, 189465),
    (F(3), 830, 125000),
    (F(4), 912, 62500),
]
for v, a, r in choices:
    assert F(r, 10**6)**v.denominator * 2**v.numerator >= 1
    assert ((1 + F(r,10**6))/2)**1000 * 2**a <= 1

def distance(lg, s, charge, start):
    """Lower bound, log size lg, with independent low list length 2^start."""
    best = None
    for j in range(start+1, lg+1):
        # (j-start)/(2^192-1) <= 2^-q.
        q = 192 - (j-start).bit_length()
        for v, a, _ in choices:
            b = min(a*2**j//1000, q*s) - charge
            t = floor((2**(lg-j)*b - 192*s)/v)
            if best is None or t > best[0]:
                best = (t, j, v)
    return best

def weights(k):
    lg = k+3
    w = distance(lg, 1, 147, 4)[0]
    if k>=14:
        g = (lg+7)//2
        w = max(w,distance(g,1,77,7)[0]*2**(lg-g))
    if k>=9:
        w=min(w,min(distance(lg,s,158,4)[0] for s in range(2,13)))
    return w

test_params={8:(168,244,8),9:(260,296,10),10:(368,380,13),
              11:(488,496,18),12:(600,600,25),13:(700,704,36)}
def sample(k):
    a,b,h=test_params[k]
    x,y=F(a,1000),F(b,1000)
    assert (x*y)**h * (1<<37)>1
    n=2**(k+3)
    w=weights(k)
    def cost(z):
        return floor(n*bits(F(2*w,n)*(1-z)))
    def loss(z):
        return next(i for i in range(39) if z**h * 2**i>=1)
    return (min(cost(y),min(cost(x),192*(h-7)-loss(x)-1)-loss(y)-5)-2)//2

def cover(k,w):
    n=2**(k+3)
    b=floor(bits(2*w*F(24,100)/n)*n)
    return max(0,(min(b,1238*106-6431)-6431-6)//2)

def gain(k,half,s):
    g=2**(17-k-half)
    if k<=7 or (k==8 and s>=2):
        d=min(185*s,256*(2**(k-1))-4)
        b=d-2-(150 if s==1 else 160)
        l=max(1,2**max(0,7-k))
        # The truncation below is charged by a binary unit for all blocks.
        return (g*b-192*s-d*l-1)//2
    if k<=13:
        return (g-1)*sample(k)
    return (g-1)*cover(k,weights(k))+cover(k,weights(k)-4096)

def saving(k,half):
    # Sum over support sizes on one nonempty side.
    return min(gain(k,half,s) - (192*s+ceil_log(12,s)) for s in range(1,13))-4

def ceil_log(n,s):
    return (comb(n,s)-1).bit_length()

for k in range(1,18):
    a=saving(k,0)
    if k<17:
        assert saving(k,1)>0
    b=max([4609]+[4608*j-saving(j,1)+2 for j in range(1,k)])+5
    assert a-b>650 and 2*a-4608*k>650
    if k>=8:
        print("low position weight",weights(k), "one complete block",
              sample(k) if k<=13 else cover(k,weights(k)))
    print(k, "saved", a, "half loss", b, "margins", a-b,2*a-4608*k)
assert (F(1,50)*F(37,50)**36)**2 * 2**43 > 1
assert F(1,50)*F(37,50)**37 > F(1,2**(37*44-1600))
q = 2**192
def loss(c):
    return F(1,2**c)

charges = [
    F(2**14,q-1) + F(2**20 + 12*(6*2**42+15)+7,q),
    8*18*18*(12*loss(150) + 4096*loss(160)),
    10*18*(12*loss(145) + 4096*loss(156)),
    4*12*((3*F(2**128,q-1))**3 + 3*(8*loss(75))**2),
    6*12*36*2**40*loss(192),
    12*1238*2**43*loss(192),
    9*(12*loss(145)+4096*loss(156))+12*2**20*loss(192),
]
assert sum(charges) + loss(320) < loss(130)
print("All inequalities passed.")

"""Exact rational checks for paper/10-native.md (the native layer).

Run with `python3 -I native_budget.py`. Every assertion is on exact fractions; the
`2^-268.9` of section 31 enters through the rational upper bound `134/125 * 2^-269`.
The constants named `fastNative`, `delta`, `extra` are recomputed from the
definitions in formal/Proofs/lean_vm/LeanVM/Privacy/{FastSelection,LowSelection}.lean.
"""

from fractions import Fraction as F
from math import log2


def loss(bits):
    return F(1, 2**bits)


def lg(x):
    x = F(x)
    return log2(x.numerator) - log2(x.denominator)


def show(name, x):
    print(f"{name:42s} 2^{lg(x):9.3f}")


# ---------------------------------------------------------------- counts (N.1)
TAG = 9
words = 2**24 * 16                      # stacked bytecode at log 24, 2^BUS_BITS words per slot
B_IV = (TAG + 8 * words) // 136 + 1     # padded blocks of the bytecode IV hash
first_tree = 4 * 2**28 + (2**28 - 1)    # 512-byte leaves: 4 blocks; one block per pair
later = sum(3 * 2**d + 2**d - 1 for d in range(23, 28))   # 384-byte leaves: 3 blocks
grinds = 6 * (2**25)                    # at most 2^25 candidates per grind
duplex = 2**11                          # main path steps of one attempt (N.1.9)
M1 = B_IV + first_tree + later + grinds + duplex
print("IV blocks", B_IV, "per-attempt prover inputs <", M1, f"(2^{lg(M1):.3f})")
assert M1 < 2**32
Q = 2**32
T = 2**26
# FastSelection.fast_transitions, recomputed
assert T * (5 * 2**28 + 4 * sum(2**d for d in range(23, 28)) + 6 * 2**25 + 2**26) + Q <= 2**58
assert T * M1 + Q <= 2**58

# ---------------------------------------------------------------- Lean constants
fastCharge = lambda m: 32 * F(m)**2 * loss(256) + m * 2**28 * loss(240) + 2**26 * 6 * loss(360)
fastNative = fastCharge(2**58)
show("fastNative", fastNative)
assert fastNative + loss(137) + loss(136) < loss(134)          # fast_budget

a = F(7, 2048)
r = a**57
p = r / 4
n, m = F(2**34), F(2**35)
collision = n**2 * (loss(512) + loss(239)) + 20 * n * loss(239) / a**6 + (2 + 2**29) * loss(256) + n**2 * loss(1344)
marks = (n * a**6)**45
tail = 12 * F(4, 5)**1024
hidden = 32 * m**2 * loss(256) + m * 2**28 * loss(1344)
completion = 4 * m**2 * loss(1600)
clean = 16 * (collision + marks + tail + hidden + completion)
afterNonce = 9 * 64 * loss(576) * a**6 + 2**33 * loss(576) * a**54
twoReturns = 2**132 * loss(1152)
oneReturn = 2**40 * 64 * loss(576) * loss(192)
shared = loss(384) * (loss(768) + loss(3072) + 2**66 * loss(512) + (2**33 * 60 * loss(256))**2)
delta = clean + 2 * (afterNonce + twoReturns + oneReturn + shared) / p
initial = 2**65 * loss(807)
paired = F(2**(6 * 192 + 2 * 28 + 4 + 3)) * loss(1024 + 807)
single = (clean + initial) * 2**(26 + 33) * loss(575)
fresh = 2 * a**57 * clean
extra = initial + paired + single + fresh
for k, v in [("r", r), ("p = r/4", p), ("collision", collision), ("marks", marks), ("tail", tail),
             ("hidden", hidden), ("completion", completion), ("clean", clean),
             ("afterNonce", afterNonce), ("twoReturns", twoReturns), ("oneReturn", oneReturn),
             ("shared (no return)", shared), ("2*old/p", 2 * (afterNonce + twoReturns + oneReturn + shared) / p),
             ("delta", delta), ("initial", initial), ("paired", paired), ("single", single),
             ("fresh", fresh), ("extra", extra)]:
    show(k, v)
assert delta <= loss(140)                                       # LowSelection.delta_le
assert extra <= loss(613)                                       # LowSelection.extra_le
assert loss(469) <= r / 4                                       # low_pass

# ---------------------------------------------------------------- Import I-P: the chain behind p >= r/4
# 57 positions uniform on [2^17, 2^20): a of them below 2^18 (prob 1/7 each), b in [2^18, 2^19) (2/7),
# c = 57 - a - b at or above 2^19 (4/7). Quotients by 16 fall in 2^13, 2^14, 2^15 classes of the three
# ranges, so given (a, b, c) the quotients are distinct with probability a product of falling factorials.
from math import comb


def falling(n, k):
    out = 1
    for i in range(k):
        out *= n - i
    return out


counts_only = F(0)
eligible = F(0)
for na in range(0, 15):
    for nb in range(0, 58 - na):
        if not 25 <= na + nb <= 40:
            continue
        nc = 57 - na - nb
        mass = comb(57, na) * comb(57 - na, nb) * F(1, 7)**na * F(2, 7)**nb * F(4, 7)**nc
        distinct = (F(falling(2**13, na), 2**(13 * na)) * F(falling(2**14, nb), 2**(14 * nb))
                    * F(falling(2**15, nc), 2**(15 * nc)))
        counts_only += mass
        eligible += mass * distinct
show("I-P: count conditions only", counts_only)
show("I-P: eligible fraction e (LowQueries.eligible)", eligible)
print(f"  e without quotients {float(counts_only):.6f}, with quotients {float(eligible):.6f}")
assert eligible >= F(44, 100)                                   # LowQueries.eligible_lower
needed = 1 / (4 * eligible)                                     # other tests must pass at least this often
other_pass = 1 - F(8, 1000)                                     # LowQueries.other_le
print(f"  other tests must pass with prob >= {float(needed):.6f}; they pass with >= {float(other_pass):.6f}")
assert other_pass >= needed
assert r * eligible * other_pass >= r / 4                       # p >= r/4 from the exact chain
assert r * F(44, 100) * F(4, 5) >= r / 4                        # the chain of LowQueries.Retention.bound

# ---------------------------------------------------------------- this section's own bounds
# Lemma N.2.2: density of a forward record of n distinct inputs, (1 - n/N)^(-n) <= 1 + 2n^2/N.
N = F(2**1600)
eta = lambda k: 2 * F(k)**2 / N
q = F(2**192)
# Import I-G, from section 31 (Proposition 31.23, Corollary 31.24): guessing bound 2^-268.9 per unopened
# position outside Omega_0, and Pr[Omega_0] <= 84/q. 2^0.1 < 134/125, so epsG below is at least 2^-268.9.
epsG = F(134, 125) * loss(269)
assert lg(epsG) >= -268.9
omega0 = 84 / q
# Prop N.5.1 (fast route), with M = T*M1 prover inputs.
M = T * M1
fast_terms = {
    "density + full collision (N.2.4)": eta(M + Q) + F(M)**2 / N,
    "Cap: last-512 collisions or zero": F(M)**2 * loss(513) + M * loss(512),
    "Dig: tree digests (first 256 bits)": F(M)**2 * loss(257),
    "Sep: IV against tag start and leaves": loss(256) + 2**28 * T * loss(256),
    "Leaf0, equal images at two positions": F(T)**2 * loss(1344) + 2**56 * loss(1344),
    "grind exhaustion Ex (once)": T * 6 * loss(360),
    "hide retained leaves (I-G) and Omega_0": Q * 2**28 * epsG + omega0,
    "hide hidden digests and roots": Q * (2**29 * T) * loss(256),
    "hide discarded leaves": Q * T * 2**28 * loss(1344),
    "en route and inverse hits (N.4.2)": Q * F(M) * loss(512) + Q * F(M) * loss(1344),
}
fast_total = sum(fast_terms.values())
for k, v in fast_terms.items():
    show("  fast: " + k, v)
show("fast total (Prop N.5.1)", fast_total)
assert fast_total <= fastNative

# Prop N.6.1 one-attempt error, relative to p: eta + 4 * (one-trial strict failure under forcing).
n1 = F(2**33)
coll1 = n1**2 * (loss(512) + loss(239)) + 10 * n1 * loss(239) / a**6 + (1 + 2**28) * loss(256) + n1**2 * loss(1344)
marks1 = (n1 * a**6)**55
tail1 = 6 * F(4, 5)**1024
one = 2 * eta(2**33 + Q) + 4 * (coll1 + marks1 + tail1)
show("one-attempt moment error (N.6.1)", one)
assert one <= delta
# Prop N.6.3 two-attempt error, as two one-sided chains relative to p^2 (r^2/p^2 <= 16).
X = afterNonce + twoReturns + oneReturn + shared
hideB = Q * 2**29 * loss(256) + Q * 2**28 * loss(1344) + Q * 2**35 * (loss(512) + loss(1344))
assert hideB <= hidden
cross = n**2 * 2**17 / a**6 * loss(1600)                        # forced outputs of B equal to outputs of A
upper = 2 * eta(2**35) + X / p + 16 * (collision + hideB)        # eta Pr[Z] + b + d
lower = X / p + 16 * (cross + collision + marks + tail + hideB)  # Pr[Z and not Inj] + c + d
two = max(upper, lower)
show("  two-attempt upper chain (N.6.3)", upper)
show("  two-attempt lower chain (N.6.3)", lower)
show("two-attempt moment error delta_2 (N.6.3)", two)
assert two <= delta
show("  margin delta - delta_2", delta - two)

# Coin space (Import I-U (c)): 27 jointly uniform words force |R| >= 2^1728; equal coins cost 1/(|R| p).
assert loss(1728) / p <= loss(1259)

# Prop N.6.5 extra passes of the prefix rule, with the density factor (1 + eta).
light = (1 + eta(2**33)) * (initial + paired + single + r * (coll1 + marks1 + tail1))
show("extra pass (N.6.5)", light)
assert light <= extra

# Prop N.4.4 tree replacement, conditional on a passing tape (LowCompletion first term).
repl = {
    "Cap": n1**2 * loss(513) + n1 * loss(512),
    "Dig": n1**2 * loss(257),
    "Sep": (1 + 2**28) * loss(256),
    "equal images at two positions": 2**56 * loss(1344),
    "Omega_0 (I-G), once": omega0,
    "retained leaves (I-G)": Q * 2**28 * epsG,
    "hidden digests": Q * 2**29 * loss(256),
    "en route and inverse hits (N.4.2)": Q * n1 * loss(512) + Q * n1 * loss(1344),
}
repl_total = sum(repl.values())
for k, v in repl.items():
    show("  repl: " + k, v)
show("tree replacement eps_rep (N.4.4)", repl_total)
assert repl_total <= loss(170)
guess_total = omega0 + Q * 2**28 * epsG
show("  guessing step, Omega_0 included", guess_total)
assert lg(guess_total) < -182.7                                 # section 31, Corollary 31.24

# Final selection numbers of light.py.
selection = 2**480 * extra + 18 * delta + loss(1024)
show("low selection", selection)
assert selection < loss(132)
print("all native assertions passed")

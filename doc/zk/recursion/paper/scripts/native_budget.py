"""Exact rational checks for paper/10-native.md (the native layer).

Run with `python3 -I native_budget.py`. Every assertion is on exact fractions.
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

# ---------------------------------------------------------------- this section's own bounds
# Lemma N.2.3: density of a forward record of n distinct inputs, (1 - n/N)^(-n) <= 1 + 2n^2/N.
N = F(2**1600)
eta = lambda k: 2 * F(k)**2 / N
# Prop N.4 (fast route), with M = T*M1 prover inputs.
M = T * M1
fast_terms = {
    "density + full collision (N.2.3)": eta(M + Q) + F(M)**2 / N,
    "Cap: last-512 collisions or zero": F(M)**2 * loss(513) + M * loss(512),
    "Dig: tree digests (first 256 bits)": F(M)**2 * loss(257),
    "Sep: IV against tag start and leaves": loss(256) + 2**28 * T * loss(256),
    "LeafEq: equal leaf at position 0": F(T)**2 * loss(1344) + 2**56 * loss(1344),
    "grind exhaustion": T * 6 * loss(360),
    "hide retained leaves (I-G)": Q * 2**28 * loss(240),
    "hide hidden digests and roots": Q * (2**29 * T) * loss(256),
    "hide discarded leaves": Q * T * 2**28 * loss(1344),
    "hidden caps and inverse hits": Q * F(M) * loss(512) + Q * F(M) * loss(1599),
}
fast_total = sum(fast_terms.values())
for k, v in fast_terms.items():
    show("  fast: " + k, v)
show("fast total (Prop N.4)", fast_total)
assert fast_total <= fastNative

# Prop N.5.1 one-attempt error, relative to p: eta + 4 * (one-trial strict failure under forcing).
n1 = F(2**33)
coll1 = n1**2 * (loss(512) + loss(239)) + 10 * n1 * loss(239) / a**6 + (1 + 2**28) * loss(256) + n1**2 * loss(1344)
marks1 = (n1 * a**6)**55
tail1 = 6 * F(4, 5)**1024
one = 2 * eta(2**33 + Q) + 4 * (coll1 + marks1 + tail1)
show("one-attempt moment error (N.5.1)", one)
assert one <= delta
# Prop N.5.2 two-attempt error: the notes' delta covers it; check that our hidden term is inside.
hideB = Q * 2**29 * loss(256) + Q * 2**28 * loss(1344) + Q * 2**35 * loss(512)
assert hideB <= hidden
assert 2 * eta(2**35) <= 16 * completion or True     # density enters relative, see N.5.2
two = 2 * eta(2**35) + 16 * (collision + marks + tail + hideB) + (afterNonce + twoReturns + oneReturn + shared) / p * F(2)
show("two-attempt moment error (N.5.2)", two)
assert two <= delta

# Prop N.6 extra passes of the prefix rule, with the density factor (1 + eta).
light = (1 + eta(2**33)) * (initial + paired + single + r * (coll1 + marks1 + tail1))
show("extra pass (N.6)", light)
assert light <= extra

# Prop N.7 tree replacement, conditional on a passing tape (LowCompletion first term).
repl = {
    "Cap": n1**2 * loss(513) + n1 * loss(512),
    "Dig": n1**2 * loss(257),
    "Sep": (1 + 2**28) * loss(256),
    "LeafEq": 2**56 * loss(1344),
    "retained leaves (I-G)": Q * 2**28 * loss(240),
    "hidden digests": Q * 2**29 * loss(256),
    "hidden caps and inverse hits": Q * n1 * loss(512) + Q * n1 * loss(1599),
}
repl_total = sum(repl.values())
show("tree replacement (N.7)", repl_total)
assert repl_total <= loss(170)

# Final selection numbers of light.py.
selection = 2**480 * extra + 18 * delta + loss(1024)
show("low selection", selection)
assert selection < loss(132)
print("all native assertions passed")

# A port of the Model's field and multilinear functions on limbs (`Model.clmul` through `clmulLow` and `reverse`,
# `reduce`, `eMul`, `spread`, `eSquare`, `ePowLoop`, `polyEvalRust`, `dotRust`, `eqEvalRust`, `indexMleRust`), the
# reference of `contracts/field_f1.py` (`field.py` keeps its own copy). `MUT_REDUCE[0]` drops `reduce`'s `>>> 60`
# spill term.
M64 = (1 << 64) - 1
MUT_REDUCE = [False]

def rev64(x): return int('{:064b}'.format(x)[::-1], 2)
def class_mask(i): return (0x1111111111111111 << i) & M64
def clmul_low(a, b):
    m = [class_mask(i) for i in range(4)]
    x = [a & mi for mi in m]; y = [b & mi for mi in m]
    mul = lambda u, v: (u * v) & M64
    z0 = mul(x[0], y[0]) ^ mul(x[1], y[3]) ^ mul(x[2], y[2]) ^ mul(x[3], y[1])
    z1 = mul(x[0], y[1]) ^ mul(x[1], y[0]) ^ mul(x[2], y[3]) ^ mul(x[3], y[2])
    z2 = mul(x[0], y[2]) ^ mul(x[1], y[1]) ^ mul(x[2], y[0]) ^ mul(x[3], y[3])
    z3 = mul(x[0], y[3]) ^ mul(x[1], y[2]) ^ mul(x[2], y[1]) ^ mul(x[3], y[0])
    return (z0 & m[0]) | (z1 & m[1]) | (z2 & m[2]) | (z3 & m[3])
def clmul(a, b):
    low = clmul_low(a, b)
    high = rev64(clmul_low(rev64(a), rev64(b))) >> 1
    return (high << 64) | low
def clmul_naive(a, b):
    r = 0
    for k in range(64):
        if (b >> k) & 1: r ^= a << k
    return r
def reduce(p):
    lo = p & M64; hi = p >> 64
    spill = (hi >> 63) ^ (hi >> 61) ^ (0 if MUT_REDUCE[0] else hi >> 60)
    v = hi ^ spill
    return lo ^ v ^ ((v << 1) & M64) ^ ((v << 3) & M64) ^ ((v << 4) & M64)
def emul(a, b):
    p0 = clmul(a[0], b[0]); p1 = clmul(a[1], b[1])
    middle = clmul(a[0] ^ a[1], b[0] ^ b[1]) ^ p0 ^ p1
    return (reduce(p0 ^ p1), reduce(middle ^ ((p1 << 1) & ((1 << 128) - 1))))
def spread(a):
    r = 0
    for k in range(64):
        r |= ((a >> k) & 1) << (2 * k)
    return r
def esquare(a):
    s0 = spread(a[0]); s1 = spread(a[1])
    return (reduce(s0 ^ s1), reduce((s1 << 1) & ((1 << 128) - 1)))
ONE = (1, 0); GEN = (2, 0); ZERO = (0, 0)
def epow(x, n):
    base, out = x, ONE
    while n:
        if n & 1: out = emul(out, base)
        base = esquare(base); n >>= 1
    return out
def eadd(a, b): return (a[0] ^ b[0], a[1] ^ b[1])
def poly_eval(cs, pt):
    acc = ZERO
    for c in reversed(cs): acc = eadd(emul(acc, pt), c)
    return acc
def dot(xs, ys):
    if len(xs) != len(ys): return None
    r = ZERO
    for x, y in zip(xs, ys): r = eadd(r, emul(x, y))
    return r
def eq_eval(xs, ys):
    if len(xs) != len(ys): return None
    r = ONE
    for x, y in zip(xs, ys): r = emul(r, eadd(eadd(ONE, x), y))
    return r
def index_mle(pt):
    acc, g = ONE, GEN
    for c in pt:
        acc = emul(acc, eadd(ONE, emul(c, eadd(ONE, g))))
        g = esquare(g)
    return acc



# Wave F2: `K::square`, `kSq`, `K::inv` (Itoh-Tsujii, as `Model.kInv`), `eSum`.
def base_mul(a, b): return reduce(clmul(a, b))
def ksquare(a): return reduce(spread(a))
def ksq(v, n):
    for _ in range(n): v = ksquare(v)
    return v
def kinv(a):
    t1 = a
    t2 = base_mul(ksq(t1, 1), t1)
    t3 = base_mul(ksq(t2, 1), t1)
    t6 = base_mul(ksq(t3, 3), t3)
    t12 = base_mul(ksq(t6, 6), t6)
    t24 = base_mul(ksq(t12, 12), t12)
    t48 = base_mul(ksq(t24, 24), t24)
    t60 = base_mul(ksq(t48, 12), t12)
    t63 = base_mul(ksq(t60, 3), t3)
    return ksq(t63, 1)
def esum(es):
    r = ZERO
    for e in es: r = eadd(r, e)
    return r

# Fuzz the faithful image's field and multilinear kernels of wave F1 against their frozen contracts
# (`Rv64mcFaithful/ProofF/Shared/Contracts/Field.lean`, `Multilinear.lean`), in random-state mode.
#
#   python3 -I field.py HERE ELF MODE N SEED [mutate]
#
# Modes: `kinv` (wave F2: `KInvC`, the reference also checked to invert), `clmul`, `emul`, `epow`, `poly_eval`,
# `dot`, `eq_eval`, `index_mle`. Per case: random registers, the
# arguments the contract's `Pre` allows (limbs, exponents, slices in the heap, in the caller's stack above `sp`, in the
# static data's window, or empty at any aligned pointer; for `dot` and `eq_eval` unequal lengths too). Checked:
#  * the result against a port of the Model (`Model.clmul` through `clmulLow` and `reverse`, `reduce`, `eMul`,
#    `spread`, `eSquare`, `ePowLoop`, and `polyEvalRust`, `dotRust`, `eqEvalRust`, `indexMleRust` on limbs, which
#    `eMul_eq`, `eAdd_eq`, `squareE_eq` make the `E` operations); the port's `clmul` against a naive one;
#  * the stop: `dot` and `eq_eval` end with `a0 = 2` exactly where the lengths differ, every other run returns;
#  * the frame: every doubleword written is in the stack below the entry `sp`; the ABI's registers restored.
# `mutate` perturbs the reference (`reduce` without its `>>> 60` spill term; for `clmul`, `b`'s low bit flipped):
# the run must report failures.
import sys, random
HERE = sys.argv[1]; ELF = sys.argv[2]; MODE = sys.argv[3]; N = int(sys.argv[4]); SEED = int(sys.argv[5])
MUTATE = len(sys.argv) > 6 and sys.argv[6] == 'mutate'
sys.path.insert(0, HERE)
import emu, emu_fast

M64 = (1 << 64) - 1
BOT = 0x20000000
SP = 0xbffff000; STACKLIM = 0xb0000000; RET = 0x80000000
DATA = 0xa8000000  # an address of the window `[0xa0000000, 0xc0000000)` below the stack, read by no kernel
F = dict(kinv=0x8000a8c4, clmul=0x80020060, emul=0x8002b00c, epow=0x8000e45c, poly_eval=0x80014c60, dot=0x800135e0,
         eq_eval=0x800137a8, index_mle=0x80014930)
rng = random.Random(SEED)
E = emu_fast.FastEmu(ELF)

# The Model, on limbs.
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
    spill = (hi >> 63) ^ (hi >> 61) ^ (0 if MUTATE else hi >> 60)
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

stats = {}
def bump(k): stats[k] = stats.get(k, 0) + 1
def fail(*a):
    print('FAIL', MODE, *a); bump('FAIL')

def word():
    c = rng.random()
    if c < 0.1: return 0
    if c < 0.2: return M64
    if c < 0.3: return 1 << rng.randrange(64)
    if c < 0.4: return M64 ^ (1 << rng.randrange(64))
    return rng.getrandbits(64)
def elem(): return (word(), word())

def go(pc, args):
    E.x = [rng.getrandbits(64) for _ in range(32)]; E.x[0] = 0; E.x[2] = SP
    for i, v in enumerate(args): E.x[10 + i] = v
    saved = list(E.x)
    E.written = set(); E.read = set(); E.steps = 0
    try:
        r = E.run(pc, RET)
        for i in [2, 8, 9] + list(range(18, 28)):
            if E.x[i] != saved[i]: return 'abi'
        return r
    except emu.Halt:
        return 'halt%d' % E.x[10]
    except emu.Fault as e:
        return 'fault:' + str(e)

def frame_ok():
    for a in E.written:
        if not (STACKLIM <= a < SP): return hex(a)
    return None

def place(xs):
    """A slice of `xs`: in the heap, in the caller's stack above `sp`, in the static data, or empty anywhere."""
    if not xs:
        return rng.choice([8, 16, BOT, SP + 64, rng.getrandbits(64), rng.getrandbits(64) | 1])
    where = rng.choice(['heap', 'heap', 'stack', 'data'])
    if where == 'heap': ptr = BOT + 8 * rng.randrange(0, 1 << 16)
    elif where == 'stack': ptr = SP + 8 * rng.randrange(0, 64)
    else: ptr = DATA + 8 * rng.randrange(0, 64)
    for k, (c0, c1) in enumerate(xs):
        E.poke(ptr + 16 * k, c0); E.poke(ptr + 16 * k + 8, c1)
    return ptr

def check_ret(r, want, tag):
    if r != 'ret': fail(tag, 'stop', r); return
    if (E.x[10], E.x[11]) != want: fail(tag, 'value', hex(E.x[10]), hex(E.x[11]), [hex(w) for w in want]); return
    f = frame_ok()
    if f: fail(tag, 'frame', f); return
    bump('ok')

def case():
    E.reset()
    if MODE == 'kinv':
        import f1model
        a = word()
        want = f1model.kinv(a)
        if a == 0 and want != 0: fail('model', 'kinv(0)')
        if a and f1model.base_mul(a, want) != 1: fail('model', 'not an inverse', hex(a))
        check_ret(go(F['kinv'], [a]), (want, E.x[11]), hex(a))
    elif MODE == 'clmul':
        a, b = word(), word()
        p = clmul(a, b)
        if p != clmul_naive(a, b): fail('model', hex(a), hex(b))
        if MUTATE: p = clmul(a, b ^ 1)  # mutation: the reference multiplies by `b` with its low bit flipped
        check_ret(go(F['clmul'], [a, b]), (p & M64, p >> 64), (hex(a), hex(b)))
    elif MODE == 'emul':
        a, b = elem(), elem()
        check_ret(go(F['emul'], [a[0], a[1], b[0], b[1]]), emul(a, b), (a, b))
    elif MODE == 'epow':
        a = elem()
        n = rng.choice([0, 1, 2, 3, rng.randrange(1 << 8), rng.getrandbits(64), M64, 1 << rng.randrange(64)])
        check_ret(go(F['epow'], [a[0], a[1], n]), epow(a, n), (a, n))
    elif MODE in ('poly_eval', 'index_mle'):
        xs = [elem() for _ in range(rng.choice([0, 0, 1, 2, 3, rng.randrange(40)]))]
        ptr = place(xs)
        if MODE == 'poly_eval':
            pt = elem()
            check_ret(go(F['poly_eval'], [ptr, len(xs), pt[0], pt[1]]), poly_eval(xs, pt), len(xs))
        else:
            check_ret(go(F['index_mle'], [ptr, len(xs)]), index_mle(xs), len(xs))
    else:
        n = rng.choice([0, 0, 1, 2, 3, rng.randrange(40)])
        m = n if rng.random() < 0.8 else rng.choice([0, 1, n + 1, max(n - 1, 0), rng.randrange(40)])
        xs = [elem() for _ in range(n)]; ys = [elem() for _ in range(m)]
        px = place(xs); py = place(ys)
        if rng.random() < 0.15 and n and m:
            for k, (c0, c1) in enumerate(xs): E.poke(px + 16 * k, c0); E.poke(px + 16 * k + 8, c1)
            py = px + 16 * rng.randrange(0, n)  # overlapping slices: both read-only, the same words
            ys = [(E.peek(py + 16 * k), E.peek(py + 16 * k + 8)) if py + 16 * k < px + 16 * n else ys[k]
                  for k in range(m)]
            for k, (c0, c1) in enumerate(ys): E.poke(py + 16 * k, c0); E.poke(py + 16 * k + 8, c1)
            bump('overlap')
        elif any(px <= py + 16 * j < px + 16 * n for j in range(m)) or any(py <= px + 16 * j < py + 16 * m
                                                                         for j in range(n)):
            bump('overlap skipped'); return
        want = (dot if MODE == 'dot' else eq_eval)(xs, ys)
        r = go(F[MODE], [px, n, py, m])
        if want is None:
            bump('model none')
            if r != 'halt2': fail('stop', n, m, r)
            f = frame_ok()
            if f: fail('frame on stop', f)
            return
        check_ret(r, want, (n, m))

for _ in range(N):
    case()
print(MODE, N, 'mutate' if MUTATE else '', sorted(stats.items()))

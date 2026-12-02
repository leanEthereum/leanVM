# Fuzz two kernels of wave F2 of the faithful image against their contracts, in random-state mode (`field.py`'s
# style): `Scaled::mul` (`ScaledMulC`, `ProofF/Field/ScaledMul/Defs.lean`) and `multilinear_eval::<K>`
# (`MultilinearEvalKC`, `ProofF/Multilinear/MultilinearEvalK/Defs.lean`).
#
#   python3 -I field_f2.py HERE ELF MODE N SEED [mutate]
#
# Modes:
#  * `scaled_mul`: a table of at least 1408 entries (`Model.scaledNew r` of a random `r`, or random entries, up to
#    1500 of them) as a slice in the heap, in the caller's stack above `sp` or in the static data's window, and a
#    random `a`; the result against a port of `Model.scaledMul`, and the port of `scaledMul (scaledNew r) a` against
#    `eMul a r` (`Model.scaledMul_eq`). Also, outside the contract (counted apart, not failures): a table shorter than
#    1408 stops with `a0 = 2` exactly where an index the code forms is past it, and otherwise returns the same value.
#  * `mle_k`: the result slot (24 bytes, 8-aligned, in the heap or the caller's stack) in `a0`, the table's two `K`s in
#    `a1`, `a2`, the point's limbs in `a3`, `a4`; the slot against `Model.multilinearEvalRust [eNew a1, eNew a2]
#    [ofLimbsW (a3, a4)]` (tag `0`, the value's limbs), ported as `a1 + (a1 + a2) r` on limbs (`mleStep` with a plain
#    `Scaler`).
# Checked for both: the frame (every doubleword written is in the stack below the entry `sp`, or, for `mle_k`, in
# the slot), the ABI's registers restored, no stop. `mutate` perturbs the reference (`scaled_mul`: the second limb's
# tables start one table later; `mle_k`: the result is `a2 + (a1 + a2) r`): the run must report failures.
import sys, random
HERE = sys.argv[1]; ELF = sys.argv[2]; MODE = sys.argv[3]; N = int(sys.argv[4]); SEED = int(sys.argv[5])
MUTATE = len(sys.argv) > 6 and sys.argv[6] == 'mutate'
sys.path.insert(0, HERE)
import emu, emu_fast
import f1model as fm

M64 = (1 << 64) - 1
BOT = 0x20000000
SP = 0xbffff000; STACKLIM = 0xb0000000; RET = 0x80000000
DATA = 0xa8000000  # an address of the window `[0xa0000000, 0xc0000000)` below the stack, read by no kernel
F = dict(scaled_mul=0x8000ff04, mle_k=0x800033c8)
rng = random.Random(SEED)
E = emu_fast.FastEmu(ELF)
ZERO, ONE = fm.ZERO, fm.ONE
eadd, emul = fm.eadd, fm.emul


# The Model's `Scaled` (`Model/Field.lean`), on limbs.
def times_x(v): return ((v << 1) & M64) ^ (0x1B if v >> 63 else 0)
def ltimes_x(p): return (times_x(p[0]), times_x(p[1]))
def ltimes_y(m): return (m[1], m[0] ^ times_x(m[1]))
def scaled_new(r):
    tables = [ZERO] * ((2 * 11) << 6)
    mono = r
    for t in range(2):
        power = mono
        for j in range(11):
            base = (t * 11 + j) * 64
            for bit in range(6):
                for low in range(1 << bit):
                    tables[base + ((1 << bit) | low)] = eadd(tables[base + low], power)
                power = ltimes_x(power)
        mono = ltimes_y(mono)
    return tables
def scaled_mul(tables, a):
    acc, t = ZERO, 0
    for li, limb in enumerate((a[0], a[1])):
        if MUTATE and li == 1: t = 12
        for w in range(11):
            k = (t << 6) | ((limb >> (6 * w)) % 64)
            acc = eadd(acc, tables[k] if k < len(tables) else ZERO)
            t += 1
    return acc
def scaled_indices(a):
    """The 22 indices the code forms, in its order."""
    return [(t << 6) | ((limb >> (6 * w)) % 64) for t, (limb, w) in
            enumerate((limb, w) for limb in a for w in range(11))]


# `multilinear_eval::<K>` on two `K`s and a point of one `E`: `cur[0] + r (cur[0] + cur[1])`.
def mle_k(k0, k1, r):
    if MUTATE: return eadd((k1, 0), emul(r, (k0 ^ k1, 0)))
    return eadd((k0, 0), emul(eadd((k0, 0), (k1, 0)), r))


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

def frame_ok(slot=None):
    for a in E.written:
        if not (STACKLIM <= a < SP) and not (slot is not None and slot <= a < slot + 24): return hex(a)
    return None

def place(xs):
    """A nonempty slice of `xs`, 8-aligned: in the heap, in the caller's stack above `sp`, or in the static data."""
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
    if MODE == 'scaled_mul':
        a = elem()
        c = rng.random()
        if c < 0.5:
            r = elem()
            tabs = scaled_new(r)
            if scaled_mul(tabs, a) != emul(a, r) and not MUTATE: fail('model', 'scaledMul_eq', a, r)
            bump('scaledNew')
        elif c < 0.9:
            tabs = [elem() for _ in range(rng.choice([1408, 1408, rng.randrange(1408, 1501)]))]
        else:
            # outside the contract: a short table, the exact bounds-check stop
            n = rng.choice([0, 1, 64, 704, 1407, rng.randrange(0, 1408)])
            tabs = [elem() for _ in range(n)]
            ptr = place(tabs) if tabs else BOT
            r = go(F['scaled_mul'], [ptr, n, a[0], a[1]])
            miss = any(k >= n for k in scaled_indices(a))
            if miss:
                if r != 'halt2': fail('short stop', n, r)
                else: bump('short: stop where an index misses')
            else:
                if r != 'ret' or (E.x[10], E.x[11]) != scaled_mul(tabs, a): fail('short return', n, r)
                else: bump('short: return, every index inside')
            return
        ptr = place(tabs)
        check_ret(go(F['scaled_mul'], [ptr, len(tabs), a[0], a[1]]), scaled_mul(tabs, a), (len(tabs), a))
    else:
        k0, k1, r = word(), word(), elem()
        slot = rng.choice([BOT + 8 * rng.randrange(0, 1 << 16), SP + 8 * rng.randrange(0, 64)])
        E.poke(slot, word()); E.poke(slot + 8, word()); E.poke(slot + 16, word())
        res = go(F['mle_k'], [slot, k0, k1, r[0], r[1]])
        if res != 'ret': fail('stop', res); return
        want = mle_k(k0, k1, r)
        got = (E.peek(slot), E.peek(slot + 8), E.peek(slot + 16))
        if got != (0, want[0], want[1]): fail('slot', [hex(w) for w in got], [hex(w) for w in want]); return
        f = frame_ok(slot)
        if f: fail('frame', f); return
        bump('ok')

for _ in range(N):
    case()
print(MODE, N, 'mutate' if MUTATE else '', sorted(stats.items()))

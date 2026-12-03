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
#
# Added after the F2 review (R1-5), for the paths the fixtures miss:
#  * `esum_chain` (`ESumChainC`, `Shared/Contracts/Field.lean`): a canonical heap (`fuzz.py`'s `rand_canon`) in the
#    allocator's static, and a `Chain` (on the caller's stack or inside a block in use it does not own) whose halves
#    are each `None` (`buf = 0`, the other words random), an empty `IntoIter` without a buffer (capacity `0`, a
#    dangling pointer, unaligned or not), or an `IntoIter` over a block in use of `16 cap` bytes with the elements left
#    from `ptr` to `end` (an empty one at any `ptr` inside, aligned or not). Checked: the sum of the elements left
#    (`fm.esum`), the hole list in memory as `llff.deallocate` of half `a`'s then half `b`'s buffer, `used` less their
#    sizes, the frame (`HeapW` owning the two buffers: the stack below `sp`, the allocator's static, the heap outside
#    the blocks in use it does not own), the ABI, no stop. `mutate`: the reference drops half `b`'s elements.
#  * `mle_e_table`: `multilinear_eval::<E>` on a table of `2^k` entries (`k` from 9 to 11, so that its first rounds
#    take `Scaler`'s table path) and a point of `k` coordinates, on a heap of one hole; every call of `Scaled::mul`
#    is hooked (all from the second call site, `0x8000265c`, which no fixture reaches): `ScaledMulC`'s `Pre` (the
#    table 8-aligned in the heap outside every hole, at least `1408` entries) at entry, the value against the port of
#    `Model.scaledMul` at its return; and the result's slot against the Model's fold. `mutate` as `scaled_mul`'s.
import sys, random
HERE = sys.argv[1]; ELF = sys.argv[2]; MODE = sys.argv[3]; N = int(sys.argv[4]); SEED = int(sys.argv[5])
MUTATE = len(sys.argv) > 6 and sys.argv[6] == 'mutate'
sys.path.insert(0, HERE)
import emu, emu_fast
import f1model as fm
import llff
from llff import align_size

M64 = (1 << 64) - 1
BOT = 0x20000000
SP = 0xbffff000; STACKLIM = 0xb0000000; RET = 0x80000000
DATA = 0xa8000000  # an address of the window `[0xa0000000, 0xc0000000)` below the stack, read by no kernel
F = dict(scaled_mul=0x8000ff04, mle_k=0x800033c8, esum_chain=0x8000107c, mle_e_table=0x80002404)
TOP = 0x78000000
ALLOC = 0xa0002008; SELF = ALLOC + 8
SITE2 = 0x8000265c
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

# ---- the allocator's state in memory (as `fuzz.py`) ----
def put_holes(hs):
    E.poke(SELF + 0, 0); E.poke(SELF + 16, BOT); E.poke(SELF + 24, TOP); E.poke(SELF + 32, 0)
    nxt = SELF + 8
    for a, s in hs:
        E.poke(nxt, a); E.poke(a, s); nxt = a + 8
    E.poke(nxt, 0)
def get_holes():
    hs = []; p = E.peek(SELF + 8)
    while p:
        hs.append((p, E.peek(p))); p = E.peek(p + 8)
        if len(hs) > 100: return None
    return hs
def rand_canon():
    """`fuzz.py`'s tiling of the heap by blocks in use and holes, with more blocks of a multiple of 16 bytes."""
    live = []; holes = []; a = BOT; lasthole = False
    for _ in range(rng.randrange(0, 12)):
        s = 16 * rng.randrange(1, 9) if rng.random() < 0.6 else 8 * rng.randrange(2, 12)
        if rng.random() < 0.3 and not lasthole: holes.append((a, s)); lasthole = True
        else: live.append((a, s)); lasthole = False
        a += s
    if rng.random() < 0.6:
        if lasthole: b, _ = holes.pop(); holes.append((b, TOP - b))
        else: holes.append((a, TOP - a))
    else:
        gap = rng.choice([0, 16, 24, 64, 4096])
        live.append((a, TOP - gap - a))
        if gap: holes.append((TOP - gap, gap))
    return holes, live


def esum_half(h, live, taken):
    """Half at `h`: its words, its elements left, its owned block (or None)."""
    kind = rng.choice(['none', 'none', 'dangle', 'buf', 'buf', 'buf'])
    cands = [(b, s) for b, s in live if s % 16 == 0 and s <= 1024 and (b, s) not in taken]
    if kind == 'buf' and not cands: kind = 'dangle'
    if kind == 'none':
        ws = [0] + [rng.getrandbits(64) for _ in range(3)]
        es, blk = [], None
    elif kind == 'dangle':
        d = rng.choice([8, 16, 1, 3, 0x1000, rng.getrandbits(64) | 1])
        ws = [d, d, 0, d]; es, blk = [], None
    else:
        b, sz = rng.choice(cands); cap = sz // 16
        i = rng.randrange(0, cap + 1); n = rng.randrange(0, cap - i + 1)
        ptr = b + 16 * i
        if n == 0 and rng.random() < 0.3: ptr = b + rng.randrange(0, 16 * cap + 1)
        es = [elem() for _ in range(n)]
        for k, (c0, c1) in enumerate(es):
            E.poke(ptr + 16 * k, c0); E.poke(ptr + 16 * k + 8, c1)
        ws = [b, ptr, cap, ptr + 16 * n]; blk = (b, sz)
    for k, w in enumerate(ws): E.poke(h + 8 * k, w)
    return es, blk

def case_esum():
    holes, live = rand_canon()
    put_holes(holes)
    used = sum(s for _, s in live); E.poke(ALLOC, used)
    for b, s in live:
        for o in range(0, min(s, 128), 8): E.poke(b + o, rng.getrandbits(64))
    taken = []
    # the `Chain`: on the caller's stack, or inside a block in use of at least 64 bytes it will not own
    big = [(b, s) for b, s in live if s >= 64 and b + s < TOP]
    if big and rng.random() < 0.3:
        b, s = rng.choice(big); taken.append((b, s)); a = b + 8 * rng.randrange(0, (s - 64) // 8 + 1)
    else:
        a = SP + 8 * rng.randrange(0, 64)
    ea, ba = esum_half(a, live, taken)
    if ba: taken.append(ba)
    eb, bb = esum_half(a + 32, live, taken)
    own = [x for x in (ba, bb) if x]
    m = holes
    for x in own:
        m = llff.deallocate(m, BOT, TOP, x[0], x[1])
        if m is None: fail('model none'); return
    r = go(F['esum_chain'], [a])
    tag = (len(ea), len(eb), ba, bb)
    if r != 'ret': fail('stop', tag, r); return
    want = fm.esum(ea + ([] if MUTATE else eb))
    if (E.x[10], E.x[11]) != want: fail('value', tag); return
    if get_holes() != m: fail('holes', tag, get_holes(), m); return
    if E.peek(ALLOC) != used - sum(s for _, s in own): fail('used', tag); return
    prot = [x for x in live if x not in own]
    for w in E.written:
        if not (STACKLIM <= w < SP or ALLOC <= w < ALLOC + 48 or
                (BOT <= w < TOP and not any(b <= w < b + s for b, s in prot))):
            fail('frame', tag, hex(w)); return
    bump('ok %s/%s' % ('none' if E.peek(a) == 0 else 'some', 'none' if E.peek(a + 32) == 0 else 'some'))


def mle_e(evals, point):
    cur = list(evals)
    for r in point:
        h = len(cur) // 2
        cur = [eadd(cur[2 * i], emul(eadd(cur[2 * i], cur[2 * i + 1]), r)) for i in range(h)]
    return cur[0]

def case_mle_e():
    k = rng.choice([9, 9, 10, 11])
    evals = [elem() for _ in range(1 << k)]
    point = [elem() for _ in range(k)]
    put_holes([(BOT, TOP - BOT)]); E.poke(ALLOC, 0)
    ep = BOT + 0x4000000; pp = ep + 16 * len(evals) + 64
    for i, (c0, c1) in enumerate(evals): E.poke(ep + 16 * i, c0); E.poke(ep + 16 * i + 8, c1)
    for i, (c0, c1) in enumerate(point): E.poke(pp + 16 * i, c0); E.poke(pp + 16 * i + 8, c1)
    # the inputs inside a block in use, so that the hole list must miss them
    put_holes([(BOT, ep - BOT), (pp + 16 * k + 64, TOP - pp - 16 * k - 64)])
    E.poke(ALLOC, pp + 16 * k + 64 - ep)
    slot = SP + 8 * rng.randrange(0, 64)
    calls = []
    def on_mul(e):
        ra, ptr, n, a = e.x[1], e.x[10], e.x[11], (e.x[12], e.x[13])
        if ra != SITE2: fail('site', hex(ra)); return
        hs = get_holes()
        if not (n >= 1408 and ptr % 8 == 0 and BOT <= ptr and ptr + 16 * n <= TOP and
                not any(b < ptr + 16 * n and ptr < b + s for b, s in hs)):
            fail('Pre', hex(ptr), n); return
        tabs = [(e.peek(ptr + 16 * i), e.peek(ptr + 16 * i + 8)) for i in range(n)]
        calls.append(scaled_mul(tabs, a))
        def on_ret(e2):
            del e2.hooks[SITE2]
            if (e2.x[10], e2.x[11]) != calls[-1]: fail('scaled_mul value'); return
            bump('scaled_mul at site 2: ok')
        e.hooks[SITE2] = on_ret
    E.hooks = {F['scaled_mul']: on_mul}
    try:
        r = go(F['mle_e_table'], [slot, ep, len(evals), pp, k])
    finally:
        E.hooks = {}
    if r != 'ret': fail('stop', k, r); return
    want = mle_e(evals, point)
    got = (E.peek(slot), E.peek(slot + 8), E.peek(slot + 16))
    if got != (0, want[0], want[1]): fail('slot', k); return
    if not calls: fail('no table path', k); return
    bump('ok')


def case():
    E.reset()
    if MODE == 'esum_chain': return case_esum()
    if MODE == 'mle_e_table': return case_mle_e()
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

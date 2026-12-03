# Unit fuzz of wave T3's new contracts (`Shared/Contracts/VecRuntime.lean`) from random states, including those the
# fixtures never reach (`drop<RingWeight>`, empty vectors, the `Err` of the allocation, adversarial slots).
#
#   python3 -I wt3.py HERE ELF MODE N SEED [MUT]
#
# Modes:
#   frob    `Frobenius8C`: random limbs, `p` small or with `8 p` near `2^64`; the result against `field.esquare`
#           iterated `8 p` times; nothing written; the ABI's registers restored.
#   box     `BoxNewUninitC`: on a heap with random blocks in use, the result a new block of `alignSize 80` bytes,
#           8-aligned, apart from every block in use; the hole list after = before minus that block; the top at
#           most `tau + alignSize 80`; with a full heap, `halt` (the stop) exactly when no room.
#   clone   `CloneEC`: random source (0 to 9 elements, on the stack or in a block in use), `sret` on the stack or
#           in a block in use (the `Pre`'s `OffFree`, `Apart`); header `(n, ptr, n)`, contents, the one new block
#           (also for `n = 0`: the hole list after = before minus `[ptr, ptr + alignSize (16 n))`, `used` grown by
#           its size), the frame (`sret`'s 24 bytes, the stack, the static, the free heap). A quarter of the cases
#           run on a heap of 16 to 160 bytes: a stop is `a0 = 2` without `Room` at `P` (`CloneEC.stop`).
#   fromelem `FromElemEC`: random `n` (0 to 40), `sret` on the stack or in a block in use; header `(n, ptr, n)`,
#           every element `(0, 0)` (the new block filled with junk first), one new block exactly when `n > 0`; a
#           quarter of the cases on a small heap, as `clone`'s (`FromElemEC.stop`).
#   rwdrop  `RingWeightDropC`: two `Vec<E>`s built by `from_elem` (capacity `0` or not), a `RingWeight` of them on the
#           stack or in a block in use; after the drop the hole list is the one before the two clones.
#   badargs negative controls of the `Pre`: `clone` with `sret` overlapping the source, `fromelem` with `sret` in a
#           free hole, `box` (none: it takes no argument).
#
# MUT=1 switches on mutations of the references: `frob-one-short` (`8 p - 1` squarings), `clone-cap-zero` (the
# reference's capacity `0`), `fromelem-one` (the reference's elements `(1, 0)`), `rwdrop-keep` (the reference keeps
# the coefficients' block), `stop-p-low` (a stop's `Room` checked at `P - 32`, more than `minSize` low).
import sys, random, time
HERE = sys.argv[1]; ELF = sys.argv[2]; MODE = sys.argv[3]; N = int(sys.argv[4]); SEED = int(sys.argv[5])
sys.path.insert(0, HERE)
import emu, emu_fast
from llff import align_size
MUT = set()
if len(sys.argv) > 6 and sys.argv[6] == '1':
    MUT = {'frob-one-short', 'clone-cap-zero', 'fromelem-one', 'rwdrop-keep', 'stop-p-low'}

BOT = 0x20000000; TOP = 0x78000000; SP = 0xbffff000; STACKLIM = 0xb0000000; RET = 0x80000000
ALLOC = 0xa0002008; SELF = ALLOC + 8; STAT = 48
F = dict(frob=0x80014df4, box=0x8002a7e8, clone=0x8002b6d0, fromelem=0x800044e4, rwdrop=0x80001d30)
rng = random.Random(SEED)
E = emu_fast.FastEmu(ELF)
stats = {}
M64 = (1 << 64) - 1


def bump(k): stats[k] = stats.get(k, 0) + 1


def fail(*a):
    print('FAIL', MODE, *a); bump('FAIL')


def go(pc, args, limit=5_000_000):
    E.x = [rng.getrandbits(64) for _ in range(32)]; E.x[0] = 0; E.x[2] = SP
    for i, v in enumerate(args): E.x[10 + i] = v
    saved = list(E.x)
    E.written = set(); E.steps = 0
    try:
        r = E.run(pc, RET, limit)
        for i in [2, 8, 9] + list(range(18, 28)):
            if E.x[i] != saved[i]: return 'abi'
        return r
    except emu.Halt:
        return 'halt%d' % E.x[10]
    except emu.Fault as e:
        return 'fault:' + str(e)


# --- `E::square` (`field.py`'s, which runs as a script on import): the spreads and the reduction ---

def reduce(p):
    lo = p & M64; hi_ = p >> 64
    v = hi_ ^ (hi_ >> 63) ^ (hi_ >> 61) ^ (hi_ >> 60)
    return lo ^ v ^ ((v << 1) & M64) ^ ((v << 3) & M64) ^ ((v << 4) & M64)


def spread(a):
    return sum(((a >> k) & 1) << (2 * k) for k in range(64))


def esquare(a):
    s0 = spread(a[0]); s1 = spread(a[1])
    return (reduce(s0 ^ s1), reduce((s1 << 1) & ((1 << 128) - 1)))


# --- the heap: `wt2.py`'s `empty_heap`, then blocks in use carved by the image's own allocator (`box`) ---

def empty_heap(top=TOP):
    E.poke(ALLOC, 0); E.poke(SELF, 0); E.poke(SELF + 16, BOT); E.poke(SELF + 24, top); E.poke(SELF + 32, 0)
    E.poke(SELF + 8, BOT); E.poke(BOT, top - BOT); E.poke(BOT + 8, 0)


def holes():
    hs = []; pnt = E.peek(SELF + 8)
    while pnt: hs.append((pnt, E.peek(pnt))); pnt = E.peek(pnt + 8)
    return hs


def hi(top=TOP):
    hs = holes()
    return next((a for a, z in hs if a + z == top), top)


def carve(k):
    """`k` blocks in use, 80 bytes each, by calls of `box_new_uninit`; one of them freed by nobody (gaps)."""
    bs = []
    for _ in range(k):
        r = go(F['box'], [])
        if r != 'ret': return None
        bs.append(E.x[10])
    return bs


def frame_ok(outs, live, own=()):
    """Every doubleword written lies in the callee's stack, an `Out`, the allocator's static, or the heap outside
    the blocks in use at entry (those of `own` excepted)."""
    for w in E.written:
        if STACKLIM <= w < SP or any(lo <= w < hi_ for lo, hi_ in outs) or ALLOC <= w < ALLOC + STAT:
            continue
        if BOT <= w < TOP and not any(b <= w < b + s for b, s in live if (b, s) not in own):
            continue
        return hex(w)
    return None


def put_elems(a, xs):
    for k, (lo, hi_) in enumerate(xs): E.poke(a + 16 * k, lo); E.poke(a + 16 * k + 8, hi_)


def get_elems(a, n):
    return [(E.peek(a + 16 * k), E.peek(a + 16 * k + 8)) for k in range(n)]


# --- modes ---

def t_frob():
    E.reset()
    v = (rng.getrandbits(64), rng.getrandbits(64))
    p = rng.choice([0, 1, 2, 3, 7, rng.randrange(0, 8), rng.randrange(8, 40)])
    r = go(F['frob'], [v[0], v[1], p], 50_000_000)
    if r != 'ret': fail('run', r); return
    want = v
    for _ in range(8 * p - (1 if 'frob-one-short' in MUT and p else 0)): want = esquare(want)
    if (E.x[10], E.x[11]) != want: fail('value', p); return
    if E.written: fail('wrote', hex(min(E.written))); return
    bump('ok')


def t_box():
    E.reset()
    full = rng.random() < 0.2
    top = BOT + rng.choice([0x40, 0x50, 0x60, 0xa0]) if full else TOP
    empty_heap(top)
    bs = carve(rng.randrange(0, 3)) if not full else []
    if bs is None: bump('carve failed'); return
    live = [(b, align_size(80)) for b in bs]
    tau = hi(top); before = holes()
    r = go(F['box'], [])
    room = tau + align_size(80) <= top or any(z >= align_size(80) for a, z in before if a + z != top)
    if r.startswith('halt'):
        if r != 'halt2' or room: fail('stop', r, room); return
        bump('stop'); return
    if r != 'ret': fail('run', r); return
    q = E.x[10]
    if q % 8 or not (BOT <= q and q + align_size(80) <= top): fail('block', hex(q)); return
    if any(not (q + align_size(80) <= b or b + s <= q) for b, s in live): fail('overlaps a live block'); return
    if hi(top) > tau + align_size(80) and q + align_size(80) > tau + align_size(80): fail('peak'); return
    w = frame_ok([], live)
    if w: fail('frame', w); return
    bump('ok')


def place(n, live, avoid=()):
    """`n` bytes on the caller's stack (above `SP`) or inside a block in use, 8-aligned, apart from `avoid`."""
    for _ in range(50):
        if live and rng.random() < 0.5:
            b, s = rng.choice(live)
            if n > s: continue
            a = b + 8 * rng.randrange(0, (s - n) // 8 + 1)
        else:
            a = SP + 0x40 + 8 * rng.randrange(0, 256)
        if all(a + n <= lo or hi_ <= a for lo, hi_ in avoid):
            return a
    return None


def used(): return E.peek(ALLOC)


def norm(hs):
    """The free bytes of a hole list as sorted, merged intervals."""
    out = []
    for a, b in sorted((a, a + z) for a, z in hs if z):
        if out and out[-1][1] == a: out[-1] = (out[-1][0], b)
        else: out.append((a, b))
    return out


def minus(hs, a, z):
    """The free intervals of `hs` with `[a, a + z)` removed, or `None` when `[a, a + z)` was not all free."""
    iv = norm(hs)
    if not any(lo <= a and a + z <= hi_ for lo, hi_ in iv): return None
    out = []
    for lo, hi_ in iv:
        if hi_ <= a or a + z <= lo: out.append((lo, hi_)); continue
        if lo < a: out.append((lo, a))
        if a + z < hi_: out.append((a + z, hi_))
    return out


def small_stop(fn, args, P, top):
    """On a heap whose one hole is `[BOT, top)`, the run of `fn`: a stop must be `a0 = 2` without `Room` at `P`
    (`tau + P + minSize <= top`, `tau = BOT`); `stop-p-low` checks it at `P - 32`, more than `minSize` low."""
    if 'stop-p-low' in MUT: P = max(P - 32, 0)
    room = BOT + P + 16 <= top
    r = go(F[fn], args)
    if r.startswith('halt'):
        if r != 'halt2' or room: fail('stop', r, 'room' if room else 'no room', hex(top)); return None
        bump('stop'); return None
    if r != 'ret': fail('run', r); return None
    bump('small ret room' if room else 'small ret no room')
    return r


def t_clone():
    E.reset()
    if rng.random() < 0.25:
        top = BOT + rng.choice([0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x80, 0xa0])
        empty_heap(top)
        n = rng.randrange(0, 8)
        src = SP + 0x200; put_elems(src, [(rng.getrandbits(64), rng.getrandbits(64)) for _ in range(n)])
        small_stop('clone', [SP + 0x100, src, n], align_size(16 * n), top)
        return
    empty_heap()
    live = [(b, align_size(80)) for b in (carve(rng.randrange(0, 4)) or [])]
    n = rng.choice([0, 0, 1, 2, 3, rng.randrange(0, 6)])
    xs = [(rng.getrandbits(64), rng.getrandbits(64)) for _ in range(n)]
    src = place(16 * n, live) if n else rng.choice([8, 16, rng.getrandbits(64)])
    if src is None: bump('no place'); return
    if n: put_elems(src, xs)
    sret = place(24, live, [(src, src + 16 * n)] if n else [])
    if sret is None: bump('no place'); return
    tau = hi(); hb = holes(); ub = used()
    r = go(F['clone'], [sret, src, n])
    if r != 'ret': fail('run', r, n); return
    cap, ptr, ln = E.peek(sret), E.peek(sret + 8), E.peek(sret + 16)
    want_cap = 0 if 'clone-cap-zero' in MUT else n
    if cap != want_cap or ln != n: fail('header', cap, ln, n); return
    if get_elems(ptr, n) != xs: fail('contents', n); return
    b = (ptr, align_size(16 * n))
    if not (BOT <= ptr and ptr + b[1] <= TOP) or any(not (ptr + b[1] <= a or a + s <= ptr) for a, s in live):
        fail('block', hex(ptr)); return
    if ptr % 8: fail('align', hex(ptr)); return
    # the block in use, also for `n = 0`: taken from the holes, `used` grown by its size
    if minus(hb, ptr, b[1]) != norm(holes()): fail('holes', n); return
    if used() - ub != b[1]: fail('used', used() - ub, n); return
    if hi() > max(tau, ptr + b[1]) or ptr + b[1] > tau + b[1] and ptr < tau: fail('peak'); return
    w = frame_ok([(sret, sret + 24)], live)
    if w: fail('frame', w); return
    bump('ok n=0' if n == 0 else 'ok')


def t_fromelem():
    E.reset()
    if rng.random() < 0.25:
        top = BOT + rng.choice([0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x80, 0xa0])
        empty_heap(top)
        n = rng.randrange(0, 8)
        small_stop('fromelem', [SP + 0x100, n], 0 if n == 0 else align_size(16 * n), top)
        return
    empty_heap()
    for a in range(BOT + 16, BOT + 0x2000, 8): E.poke(a, rng.getrandbits(64))  # junk where the block will be
    E.poke(BOT, TOP - BOT); E.poke(BOT + 8, 0)
    live = [(b, align_size(80)) for b in (carve(rng.randrange(0, 4)) or [])]
    n = rng.choice([0, 0, 1, 2, 3, rng.randrange(0, 41)])
    sret = place(24, live)
    if sret is None: bump('no place'); return
    tau = hi()
    r = go(F['fromelem'], [sret, n])
    if r != 'ret': fail('run', r, n); return
    cap, ptr, ln = E.peek(sret), E.peek(sret + 8), E.peek(sret + 16)
    if cap != n or ln != n: fail('header', cap, ln, n); return
    z = (1, 0) if 'fromelem-one' in MUT else (0, 0)
    if get_elems(ptr, n) != [z] * n: fail('elements', n); return
    if n == 0:
        if hi() != tau or ptr == 0: fail('n = 0 allocated', hex(ptr)); return
        bump('ok n=0'); return
    if not (BOT <= ptr and ptr + align_size(16 * n) <= TOP): fail('block'); return
    if any(not (ptr + align_size(16 * n) <= a or a + s <= ptr) for a, s in live): fail('overlap'); return
    if hi() > tau + align_size(16 * n): fail('peak'); return
    w = frame_ok([(sret, sret + 24)], live)
    if w: fail('frame', w); return
    bump('ok')


def t_rwdrop():
    E.reset()
    empty_heap()
    live = [(b, align_size(80)) for b in (carve(rng.randrange(0, 3)) or [])]
    before = holes()
    vecs = []
    src = SP + 0x800
    for v in range(2):
        n = rng.choice([0, 1, 3, rng.randrange(0, 6)])
        put_elems(src, [(rng.getrandbits(64), rng.getrandbits(64)) for _ in range(n)])
        r = go(F['fromelem'], [SP + 0x400 + 24 * v, n])
        if r != 'ret': bump('build failed'); return
        vecs.append([E.peek(SP + 0x400 + 24 * v + 8 * k) for k in range(3)])
    owned = [(c[1], align_size(16 * c[0])) for c in vecs if c[0]]
    rw = place(48, live)
    if rw is None: bump('no place'); return
    for v in range(2):
        for k in range(3): E.poke(rw + 24 * v + 8 * k, vecs[v][k])
    r = go(F['rwdrop'], [rw])
    if r != 'ret': fail('run', r); return
    want = list(before)
    if 'rwdrop-keep' in MUT and owned: want = None
    if holes() != want: fail('holes', [(hex(a), z) for a, z in holes()], before); return
    w = frame_ok([], live + owned, owned)
    if w: fail('frame', w); return
    bump('ok %d freed' % len(owned))


def t_badargs():
    E.reset()
    empty_heap()
    case = rng.choice(['clone-overlap', 'fromelem-free'])
    if case == 'clone-overlap':
        n = rng.randrange(2, 6)
        src = SP + 0x200
        xs = [(rng.getrandbits(64), rng.getrandbits(64)) for _ in range(n)]
        put_elems(src, xs)
        sret = src + 8 * rng.randrange(0, 2 * n - 2)
        r = go(F['clone'], [sret, src, n])
        good = r == 'ret' and get_elems(E.peek(sret + 8), n) == xs and E.peek(sret + 16) == n
        bump('clone-overlap ' + ('NOT CAUGHT' if good else 'broken'))
    else:
        n = rng.randrange(1, 6)
        sret = BOT + 8 * rng.randrange(0, 2 * n)
        r = go(F['fromelem'], [sret, n])
        good = r == 'ret' and E.peek(sret) == n and E.peek(sret + 16) == n and \
            get_elems(E.peek(sret + 8), n) == [(0, 0)] * n
        bump('fromelem-free ' + ('NOT CAUGHT' if good else 'broken'))


t0 = time.time()
MODES = dict(frob=t_frob, box=t_box, clone=t_clone, fromelem=t_fromelem, rwdrop=t_rwdrop, badargs=t_badargs)
for _ in range(N):
    MODES[MODE]()
print(MODE, N, 'seed', SEED, 'mut' if MUT else '', sorted(stats.items()), '%.0fs' % (time.time() - t0))

# Fuzz wave K1's two small leaves of the faithful image against their contracts (`ProofF/Keccak/Segments.lean`'s
# `SegmentsC`, `ProofF/Keccak/ZipNew.lean`'s `ZipNewC`), from random states.
#
#   python3 -I wk1_small.py HERE ELF MODE N SEED [MUT]
#
# Modes: `segments`, `zip_new`. MUT=1 runs a deliberately wrong reference (`segments`: the Model with `<` for `<=`;
# `zip_new`: `len` the chunk count without rounding up): each must FAIL.
#
# Per case, random registers; `segments`: a random `KeccakShape` (depth small, near the thresholds, or any word) in
# the heap, the input, the static data or the caller's stack; `zip_new`: the slot in the heap or the caller's stack
# (`DstOk`, any alignment), the `Chunks` readable (`ReadOk`, any alignment) with a nonzero chunk size, the `Iter`'s
# pointers random words or a real slice. Checked: the run returns (ABI registers restored, no `halt`, no fault); the
# post against the reference; every doubleword written on the stack below `sp` or in `Out` (`StackW`'s frame, not
# `HeapW`'s); every doubleword read in the arguments' doublewords; the surroundings kept.
import sys, random, time
HERE = sys.argv[1]; ELF = sys.argv[2]; MODE = sys.argv[3]; N = int(sys.argv[4]); SEED = int(sys.argv[5])
MUT = len(sys.argv) > 6 and sys.argv[6] == '1'
sys.path.insert(0, HERE)
import emu, emu_fast

BOT = 0x20000000; INPUT = 0x10000000; DATA = 0xa0000000
SP = 0xbffff000; STACKLIM = 0xb0000000; RET = 0x80000000; M = (1 << 64) - 1
F = dict(segments=0x8000b794, zip_new=0x8002af9c)
rng = random.Random(SEED)


class E2(emu_fast.FastEmu):
    def load(self, a, n):
        self.read.add((a & M) & ~7)
        if (a & 7) + n > 8: self.read.add(((a & M) + 8) & ~7)
        return emu_fast.FastEmu.load(self, a, n)


E = E2(ELF)
stats = {}
def bump(k): stats[k] = stats.get(k, 0) + 1
def fail(*a):
    print('FAIL', MODE, *a); bump('FAIL')

def go(pc, args, limit=100000):
    E.x = [rng.getrandbits(64) for _ in range(32)]; E.x[0] = 0; E.x[2] = SP
    for i, v in enumerate(args): E.x[10 + i] = v
    saved = list(E.x)
    E.written = set(); E.read = set(); E.steps = 0
    try:
        r = E.run(pc, RET, limit)
        for i in [2, 8, 9] + list(range(18, 28)):
            if E.x[i] != saved[i]: return 'abi'
        return r
    except emu.Halt:
        return 'halt%d' % E.x[10]
    except emu.Fault as e:
        return 'fault:' + str(e)

def dw(a, n): return set(range(a & ~7, (a + n + 7) & ~7, 8)) if n else set()
def below_sp(a): return STACKLIM <= a < SP

def rand_rd():
    k = rng.choice(['heap', 'input', 'stack', 'data'])
    base = dict(heap=BOT + 0x100000, input=INPUT, stack=SP + 0x4000, data=DATA)[k]
    return k, base + rng.randrange(0, 4096)

def rand_dst():
    if rng.random() < 0.6: return 'heap', BOT + 8 * rng.randrange(0, 4096) + rng.randrange(0, 8)
    return 'stack', SP + 8 * rng.randrange(0, 64) + rng.randrange(0, 8)

def segments_model(d):
    """`Model.KeccakShape.segments`: `(1..=24).take_while(|s| s * d <= 24).count()`, the product wrapping."""
    n = 0
    for s in range(1, 25):
        ok = ((s * d) & M) < 24 if MUT else ((s * d) & M) <= 24
        if not ok: break
        n += 1
    return n

def t_segments():
    E.reset()
    k = rng.random()
    d = (rng.randrange(0, 30) if k < 0.6 else rng.getrandbits(64) if k < 0.8
         else rng.choice([1 << 63, (1 << 63) + 1, 2 ** 64 - 1, 25]))
    kd, a = rand_rd(); a &= ~7
    E.poke(a, rng.getrandbits(64)); E.poke(a + 8, d)
    r = go(F['segments'], [a])
    if r != 'ret': fail('run', r, d); return
    if E.x[10] != segments_model(d): fail('value', d, E.x[10]); return
    for w in E.written:
        if not below_sp(w): fail('frame', hex(w)); return
    for w in E.read:
        if w not in dw(a, 16): fail('read', hex(w)); return
    bump('ok %d' % E.x[10])

def zip_len(ln, cs, p, e):
    a = ln // cs + (0 if ln % cs == 0 or MUT else 1)
    return min(a, ((e - p) & M) >> 4)

def t_zip():
    E.reset()
    kd, dst = rand_dst(); ks, src = rand_rd(); dst &= ~7; src &= ~7
    if dst < src + 24 and src < dst + 56 and rng.random() < 0.8: return
    ln = rng.choice([0, 1, 63, 64, 65, 1600, rng.getrandbits(64), rng.randrange(0, 5000)])
    cs = rng.choice([1, 2, 64, 63, rng.getrandbits(64) | 1, rng.randrange(1, 200)])
    if rng.random() < 0.5:
        p = BOT + 16 * rng.randrange(0, 1000); e = p + 16 * rng.randrange(0, 100)
    else:
        p, e = rng.getrandbits(64), rng.getrandbits(64)
    wins = [(dst - 24, dst + 80), (src - 24, src + 48)]
    for lo, hi in wins: E.put_bytes(lo, bytes(rng.getrandbits(8) for _ in range(hi - lo)))
    for o, v in ((0, rng.getrandbits(64)), (8, ln), (16, cs)):
        E.put_bytes(src + o, v.to_bytes(8, 'little'))
    words = [int.from_bytes(E.get_bytes(src + o, 8), 'little') for o in (0, 8, 16)]
    before = [E.get_bytes(lo, hi - lo) for lo, hi in wins]
    r = go(F['zip_new'], [dst, src, p, e])
    if r != 'ret': fail('run', r); return
    want = words + [p, e, 0, zip_len(words[1], words[2], p, e)]
    got = [int.from_bytes(E.get_bytes(dst + 8 * k, 8), 'little') for k in range(7)]
    if got != want: fail('zip', kd, ks, got, want); return
    for (lo, hi), bf in zip(wins, before):
        af = E.get_bytes(lo, hi - lo)
        for k in range(hi - lo):
            a = lo + k
            if not dst <= a < dst + 56 and af[k] != bf[k] and not below_sp(a): fail('bytes', hex(a)); return
    for w in E.written:
        if not (below_sp(w) or (dst & ~7) <= w < dst + 56): fail('frame', hex(w)); return
    for w in E.read:
        if w not in dw(src, 24): fail('read', hex(w)); return
    bump('ok %s %s' % (kd, ks))

t0 = time.time()
for _ in range(N):
    if MODE == 'segments': t_segments()
    elif MODE == 'zip_new': t_zip()
    else: sys.exit('mode?')
print(MODE, N, 'seed', SEED, 'mut' if MUT else '', sorted(stats.items()), '%.0fs' % (time.time() - t0))

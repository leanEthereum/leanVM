# Fuzz `linear_transpose::<E>` of the faithful image against `LinearTransposeC`
# (`ProofF/Keccak/LinearTranspose/Defs.lean`, track K, wave K1) from random states: the stop and the frame, which
# `capture.py` does not check, besides the post and the heap.
#
#   python3 -I wk1_lineartranspose.py HERE ELF N SEED [MUT]
#
# Per case: a random hole list in memory (`llff.py`'s shapes, the allocator's static at `0xa0002008`, `used` random),
# a slice of `E`s in the heap outside every hole, the input region, the static data or the caller's stack, of length
# 1600 (or, one case in eight, another length), the slot on the caller's stack, every other register random. Checked:
# a length other than 1600 halts with `a0 = 2` (`LtFail`) and returns never; at 1600 where `llff` finds no hole for
# 25600 bytes it halts with `a0 = 2` (no `Room`), else it returns with the ABI's registers restored, the slot a
# `Vec<E>` (capacity and length 1600) whose pointer is `llff`'s block and whose elements are the reference's, the hole
# list `llff`'s and `used` raised by 25600. The frame (`HeapW` with `Out` the slot): every doubleword written is on
# the stack below the entry `sp`, in the slot, in the allocator's static, or in a hole at entry. Every doubleword read
# lies in a window. MUT=1 runs the reference with the wrong column (`(x + 2) % 5`): every 1600 case must FAIL.
import sys, random
HERE = sys.argv[1]; ELF = sys.argv[2]; N = int(sys.argv[3]); SEED = int(sys.argv[4])
MUT = len(sys.argv) > 5 and sys.argv[5] == '1'
sys.path.insert(0, HERE)
import emu, emu_fast, llff
from contracts.k1_lineartranspose import linear_transpose, BITS, LT_P
from contracts.common import in_window

BOT, TOP = 0x20000000, 0x78000000
ALLOC = 0xa0002008; SELF = ALLOC + 8
INPUT = 0x10000000; DATA = 0xa0000000
SP = 0xbffff000; STACKLIM = 0xb0000000; RET = 0x80000000
F_LT = 0x80003b78
rng = random.Random(SEED)


class E2(emu_fast.FastEmu):
    def load(self, a, n):
        a &= emu.M64
        self.read.add(a & ~7)
        if (a & 7) + n > 8:
            self.read.add((a + 8) & ~7)
        return emu_fast.FastEmu.load(self, a, n)


E = E2(ELF)
stats = {}
def bump(k): stats[k] = stats.get(k, 0) + 1
def fail(*a):
    print('FAIL', *a); bump('FAIL')


def rand_holes():
    """Disjoint holes, sorted, each 8-aligned, at least 16 bytes; sometimes none big enough for 25600 bytes."""
    hs = []; a = BOT
    big = rng.random() < 0.85
    for _ in range(rng.randrange(0, 6)):
        a += 8 * rng.randrange(2, 4096)
        s = 8 * rng.randrange(2, 64)
        hs.append((a, s)); a += s
    if big:
        a += 8 * rng.randrange(2, 4096)
        s = rng.choice([LT_P, LT_P + 8, LT_P + 16, LT_P + 24, LT_P + 8 * rng.randrange(0, 100000), TOP - a])
        s = min(s, TOP - a)
        hs.append((a, s)); a += s
        for _ in range(rng.randrange(0, 3)):
            a += 8 * rng.randrange(2, 64)
            s = 8 * rng.randrange(2, 64)
            if a + s <= TOP: hs.append((a, s)); a += s
    return hs


def put_holes(hs, used):
    E.poke(ALLOC, used); E.poke(SELF + 0, 0); E.poke(SELF + 16, BOT); E.poke(SELF + 24, TOP); E.poke(SELF + 32, 0)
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


def inhole(hs, a): return any(b <= a < b + s for b, s in hs)


def place_slice(hs, n):
    """A slice of `n` `E`s, 8-aligned, outside every hole and the callee's stack (`ESliceH`)."""
    sz = 16 * n
    if n == 0 and rng.random() < 0.5:
        return 'any', rng.getrandbits(64)  # an empty slice asks nothing of its pointer (`ESliceH`)
    for _ in range(100):
        k = rng.choice(['heap', 'heap', 'input', 'stack', 'data'])
        if k == 'heap': p = BOT + 8 * rng.randrange(0, 1 << 20)
        elif k == 'input': p = INPUT + 8 * rng.randrange(0, 1 << 16)
        elif k == 'stack': p = SP + 64 + 8 * rng.randrange(0, 64)
        else: p = DATA + 0x3000 + 8 * rng.randrange(0, 64)
        if sz and not in_window(p, sz): continue
        if any(not (p + sz <= b or b + s <= p) for b, s in hs): continue
        return k, p
    return None, None


def case():
    E.reset()
    hs = rand_holes()
    used = rng.randrange(0, 1 << 20) * 8
    put_holes(hs, used)
    n = BITS if rng.random() < 0.875 else rng.choice([0, 1, 1599, 1601, 3200, rng.randrange(0, 4000)])
    kind, w = place_slice(hs, n)
    if w is None: return
    ws = [(rng.getrandbits(64), rng.getrandbits(64)) for _ in range(n)]
    for k, (a, b) in enumerate(ws):
        E.poke(w + 16 * k, a); E.poke(w + 16 * k + 8, b)
    slot = SP + 8 * rng.randrange(0, 8)
    if kind == 'stack' and not (slot + 24 <= w or w + 16 * n <= slot):
        slot = w + 16 * n + 8 * rng.randrange(0, 4)
    E.x = [rng.getrandbits(64) for _ in range(32)]; E.x[0] = 0; E.x[2] = SP
    E.x[10], E.x[11], E.x[12] = slot, w, n
    saved = list(E.x)
    E.written = set(); E.read = set()
    try:
        r = E.run(F_LT, RET, 3_000_000)
    except emu.Halt:
        r = 'halt%d' % E.x[10]
    except emu.Fault as e:
        r = 'fault:' + str(e)
    for a in E.read:
        if not in_window(a, 8): fail('read outside the windows', hex(a)); return
    for a in E.written:
        if not ((STACKLIM <= a < SP) or slot <= a < slot + 24 or ALLOC <= a < ALLOC + 48 or inhole(hs, a)):
            fail('frame', kind, n, hex(a)); return
    if n != BITS:
        if r != 'halt2': fail('wrong length did not stop', n, r); return
        bump('stop len'); return
    m = llff.allocate(hs, LT_P, 8)
    if m is None:
        if r != 'halt2': fail('no room did not stop', r); return
        bump('stop room'); return
    if r != 'ret': fail('run', kind, r); return
    if any(E.x[i] != saved[i] for i in [2, 8, 9] + list(range(18, 28))): fail('abi'); return
    p = m[0]
    if (E.peek(slot), E.peek(slot + 8), E.peek(slot + 16)) != (BITS, p, BITS):
        fail('header', hex(E.peek(slot)), hex(E.peek(slot + 8)), hex(p), E.peek(slot + 16)); return
    if get_holes() != m[2]: fail('holes'); return
    if E.peek(ALLOC) != used + LT_P: fail('used'); return
    want = linear_transpose(ws, MUT)
    got = [(E.peek(p + 16 * k), E.peek(p + 16 * k + 8)) for k in range(BITS)]
    if got != want: fail('elements', kind); return
    bump('ok %s' % kind)


for _ in range(N):
    case()
print('wk1_lineartranspose', N, SEED, 'MUT' if MUT else '', sorted(stats.items()))

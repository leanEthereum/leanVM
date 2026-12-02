# Fuzz wave K1's drops of the faithful image against their contracts (`ProofF/Drop/DropGlueClaimDefs.lean`,
# `ProofF/Drop/DropGlueVecPairsDefs.lean`) from random states, the image's own `deallocate` in the loop.
#
#   python3 -I wk1_drops.py HERE ELF MODE N SEED [MUT]
#
# Modes: `claim` (`drop<keccak::Claim>`), `pairs` (`drop<Vec<(Vec<E>, Vec<E>)>>`). MUT=1 runs a wrong reference (the
# last owned block expected to stay in use): each case must FAIL.
#
# Per case: a heap built with `llff.py` (blocks allocated first-fit, some freed again to leave holes), its hole list,
# bounds and `used` written to the allocator's static as `AllocAt` reads them, every block filled with noise. The
# value's `Vec`s get random capacities (zero included: a dangling pointer, no block) and lengths up to them; each
# buffer a block of `alignSize(sz * cap)`. The header on the caller's stack (at or above the entry `sp`) or inside a
# block in use that it does not own (`HdrAtN`). Checked: the run returns (no `halt`, no fault), the ABI's registers
# restored; the hole list in memory and `used` are `llff.py`'s after freeing exactly the owned blocks (`HeapPost` at
# drift 0 with `live' = live.diff bs`); every doubleword written on the stack below `sp`, in the allocator's static,
# or in the heap outside every block in use at entry that it does not own (`HeapW`); every doubleword read in a window
# (`WinOk`); the header's words kept.
import sys, random
HERE = sys.argv[1]; ELF = sys.argv[2]; MODE = sys.argv[3]; N = int(sys.argv[4]); SEED = int(sys.argv[5])
MUT = len(sys.argv) > 6 and sys.argv[6] == '1'
sys.path.insert(0, HERE)
import emu, emu_fast, llff
from llff import align_size

BOT, TOP = 0x20000000, 0x78000000
ALLOC = 0xa0002008; SELF = ALLOC + 8; ALLOC_END = ALLOC + 48
SP = 0xbffff000; STACKLIM = 0xb0000000; STACKTOP = 0xc0000000; RET = 0x80000000
F = dict(claim=0x80001e40, pairs=0x800019d8)
rng = random.Random(SEED)


def in_window(a, n):
    return (0x10000000 <= a and a + n <= 0x78000000) or (0xa0000000 <= a and a + n <= 0xc0000000)


class E2(emu_fast.FastEmu):
    def load(self, a, n):
        self.read.add((a & emu.M64) & ~7)
        if (a & 7) + n > 8:
            self.read.add(((a & emu.M64) + 8) & ~7)
        return emu_fast.FastEmu.load(self, a, n)


E = E2(ELF)
stats = {}


def bump(k): stats[k] = stats.get(k, 0) + 1


def fail(*a):
    print('FAIL', MODE, *a); bump('FAIL')


class Heap:
    def __init__(self):
        self.holes = [(BOT, TOP - BOT)]
        self.live = {}

    def alloc(self, size):
        r = llff.allocate(self.holes, size, 8)
        assert r is not None
        a, s, self.holes = r
        self.live[a] = s
        return a

    def free(self, a):
        self.holes = llff.deallocate(self.holes, BOT, TOP, a, self.live.pop(a))
        assert self.holes is not None


def rand_cap():
    return rng.choice([0, 0, 1, 2, 3, 5, 8, 16, 25, 64, 100, rng.randrange(1, 300)])


def make_vec(H, a, sz, owned):
    """A `Vec` header at `a`: its blocks appended to `owned`; returns (cap, ptr, len)."""
    cap = rand_cap()
    ln = rng.randrange(0, cap + 1) if cap else 0
    if cap:
        ptr = H.alloc(sz * cap)
        owned.append((ptr, align_size(sz * cap)))
    else:
        ptr = rng.choice([8, 16, 0x10, rng.getrandbits(64) & ~7 & ((1 << 40) - 1)])
    E.poke(a, cap); E.poke(a + 8, ptr); E.poke(a + 16, ln)
    return cap, ptr, ln


def case():
    E.reset()
    H = Heap()
    for _ in range(rng.randrange(0, 6)):
        H.alloc(8 * rng.randrange(1, 40))
    hdr_box = H.alloc(rng.choice([88, 96, 128, 200])) if rng.random() < 0.5 else None
    for _ in range(rng.randrange(0, 4)):
        H.alloc(8 * rng.randrange(1, 40))
    owned = []
    size = 88 if MODE == 'claim' else 24
    if hdr_box is not None:
        hdr = hdr_box + 8 * rng.randrange(0, (align_size(max(size, 88)) - size) // 8 + 1)
        hdr = min(hdr, hdr_box + H.live[hdr_box] - size)
    else:
        hdr = SP + 8 * rng.randrange(0, 64)
    if MODE == 'claim':
        vecs = [make_vec(H, hdr + o, 16, owned) for o in (0, 24, 48)]
        E.poke(hdr + 72, rng.getrandbits(64)); E.poke(hdr + 80, rng.getrandbits(64))
    else:
        cap = rand_cap() % 12
        ln = rng.randrange(0, cap + 1) if cap else 0
        outer = []
        if cap:
            ptr = H.alloc(48 * cap)
            outer = [(ptr, align_size(48 * cap))]
        else:
            ptr = 8
        E.poke(hdr, cap); E.poke(hdr + 8, ptr); E.poke(hdr + 16, ln)
        for k in range(ln):
            make_vec(H, ptr + 48 * k, 16, owned)
            make_vec(H, ptr + 48 * k + 24, 16, owned)
        owned += outer
    # leave some holes: free a few unowned, non-header blocks
    keep = set(b for b, _ in owned) | ({hdr_box} if hdr_box else set())
    for b in list(H.live):
        if b not in keep and rng.random() < 0.4:
            H.free(b)
    # write the allocator and noise into blocks (not over the headers we built)
    hdrs = set()
    for b, s in H.live.items():
        if b in keep and b != hdr_box:
            continue
        for o in range(0, min(s, 256), 8):
            a = b + o
            if not (hdr <= a < hdr + size):
                E.poke(a, rng.getrandbits(64))
    E.poke(ALLOC, sum(H.live.values()))
    E.poke(SELF + 0, 0); E.poke(SELF + 16, BOT); E.poke(SELF + 24, TOP); E.poke(SELF + 32, 0)
    nxt = SELF + 8
    for a, s in H.holes:
        E.poke(nxt, a); E.poke(a, s); nxt = a + 8
    E.poke(nxt, 0)
    hdr_words = [E.peek(hdr + o) for o in range(0, size, 8)]
    unowned = {b: s for b, s in H.live.items() if (b, s) not in owned}
    unowned_words = {b: [E.peek(b + o) for o in range(0, min(s, 512), 8)] for b, s in unowned.items()}
    # the expected heap: free the owned blocks (the reference)
    expect = list(owned)
    if MUT and expect:
        expect = expect[:-1]
    H2 = Heap(); H2.holes = list(H.holes); H2.live = dict(H.live)
    for b, s in expect:
        H2.free(b)
    # run
    E.x = [rng.getrandbits(64) for _ in range(32)]; E.x[0] = 0; E.x[2] = SP; E.x[10] = hdr
    saved = list(E.x)
    E.written = set(); E.read = set(); E.steps = 0
    try:
        r = E.run(F[MODE], RET, 2_000_000)
    except emu.Halt:
        return fail('halt', E.x[10])
    except emu.Fault as e:
        return fail('fault', e)
    for i in [2, 8, 9] + list(range(18, 28)):
        if E.x[i] != saved[i]:
            return fail('abi x%d' % i)
    hs = []; p = E.peek(SELF + 8)
    while p:
        hs.append((p, E.peek(p))); p = E.peek(p + 8)
        if len(hs) > 10000:
            return fail('hole list loops')
    if hs != H2.holes:
        return fail('holes', hs[:4], H2.holes[:4], 'owned', owned)
    if E.peek(ALLOC) != sum(H2.live.values()):
        return fail('used')
    for a in E.written:
        if STACKLIM <= a < SP or ALLOC <= a < ALLOC_END:
            continue
        if BOT <= a < TOP and not any(b <= a < b + s for b, s in unowned.items()):
            continue
        return fail('write outside HeapW %x' % a)
    for a in E.read:
        if not in_window(a, 8):
            return fail('read outside the windows %x' % a)
    if [E.peek(hdr + o) for o in range(0, size, 8)] != hdr_words:
        return fail('header changed')
    for b, ws in unowned_words.items():
        if [E.peek(b + o) for o in range(0, min(unowned[b], 512), 8)] != ws:
            return fail('an unowned block changed')
    bump('ok'); bump('frees %s' % min(len(owned), 5)); bump('hdr %s' % ('heap' if hdr_box else 'stack'))


for _ in range(N):
    case()
print('mode', MODE, 'cases', N, 'seed', SEED, 'mut', int(MUT), sorted(stats.items()))

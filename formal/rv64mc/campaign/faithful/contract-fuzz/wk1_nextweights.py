# Fuzz `verify_layer`'s `from_iter` of the faithful image (`NextWeightsC`, `ProofF/Keccak/NextWeights/Defs.lean`)
# from random states: what `capture.py` cannot check (the stop, the plain frame, the reads' windows, states the
# fixtures never reach: empty and reversed ranges, short ranges anywhere below 1600, the allocation's `Err`).
#
#   python3 -I wk1_nextweights.py HERE ELF N SEED [MUT]
#
# Per case: a canonical heap (`rand_canon`'s tiling of blocks in use and holes) with `eq_z`'s buffer one of the blocks
# in use; the iterator, `lane_weights` and `eq_z`'s header on the caller's stack or inside another block in use; the
# slot on the caller's stack; `[s, e)` with `e <= 1600` (sometimes `s > e`). Checked, against `NwPost`, `HeapStop` and
# the frame `HeapW`: a return restores the ABI's registers, the slot holds `products` (the Python `E` product), the
# hole list and `used` are `llff`'s allocation of the buffer, the buffer is fresh and ends at most `tau + nwP`; a halt
# has `a0 = 2` and no `Room` for `nwP` above `tau` (the hole list's `hi`); every doubleword written is on the stack
# below `sp`, in the slot, in the allocator's static, or in the heap outside the blocks in use; every doubleword read
# in a window. MUT=1 takes the lane weight at `j % 25` (must FAIL).
import sys, random
HERE = sys.argv[1]; ELF = sys.argv[2]; N = int(sys.argv[3]); SEED = int(sys.argv[4])
MUT = len(sys.argv) > 5 and sys.argv[5] == '1'
sys.path.insert(0, HERE)
import emu, emu_fast, llff, bcmodel
from llff import align_size
from contracts.field import e_mul

BOT, TOP = 0x20000000, 0x78000000
ALLOC = 0xa0002008; SELF = ALLOC + 8
SP = 0xbffff000; STACKLIM = 0xb0000000; RET = 0x80000000
F = 0x8002b1dc
rng = random.Random(SEED)


class E2(emu_fast.FastEmu):
    def load(self, a, n):
        self.read.add((a & emu.M64) & ~7)
        return emu_fast.FastEmu.load(self, a, n)


E = E2(ELF)
stats = {}
def bump(k): stats[k] = stats.get(k, 0) + 1
def fail(*a):
    print('FAIL', *a); bump('FAIL')
def in_window(a): return 0x10000000 <= a < 0x78000000 or 0xa0000000 <= a < 0xc0000000


def go(args, limit=60_000_000):
    E.x = [rng.getrandbits(64) for _ in range(32)]; E.x[0] = 0; E.x[2] = SP
    for i, v in enumerate(args): E.x[10 + i] = v
    saved = list(E.x)
    E.written = set(); E.read = set(); E.steps = 0
    try:
        r = E.run(F, RET, limit)
        for i in [2, 8, 9] + list(range(18, 28)):
            if E.x[i] != saved[i]: return 'abi'
        return r
    except emu.Halt:
        return 'halt%d' % E.x[10]
    except emu.Fault as e:
        return 'fault:' + str(e)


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


def rand_heap(zsz, other):
    """A canonical tiling of `[BOT, TOP)`: blocks in use and holes (no two holes adjacent, each at least 16); the
    blocks of sizes `zsz` and `other` among those in use. Ends with a hole to `TOP` (room) or a block in use to near
    `TOP` (often no room)."""
    live, holes, a, lasthole = [], [], BOT, False
    need = [zsz, other]
    rng.shuffle(need)
    k = rng.randrange(0, 6)
    pieces = [('live', s) for s in need] + [(None, 0)] * k
    rng.shuffle(pieces)
    zb = ob = None
    for kind, s in pieces:
        if kind is None:
            s = 8 * rng.randrange(2, 600)
            kind = 'hole' if rng.random() < 0.5 and not lasthole else 'live'
            if kind == 'live': live.append((a, s))
        if kind == 'hole':
            holes.append((a, s)); lasthole = True
        else:
            if s == zsz and zb is None and (a, s) not in live: zb = a; live.append((a, s))
            elif s == other and ob is None and (a, s) not in live and (a, s) != (zb, zsz):
                ob = a; live.append((a, s))
            lasthole = False
        a += s
    if rng.random() < 0.6:
        if lasthole: b, _ = holes.pop(); holes.append((b, TOP - b))
        else: holes.append((a, TOP - a))
    else:
        gap = rng.choice([0, 16, 24, 64, 4096, 1 << 20])
        live.append((a, TOP - gap - a))
        if gap: holes.append((TOP - gap, gap))
    return holes, live, zb, ob


def one():
    E.reset()
    cap = 64 + rng.randrange(0, 20); ln = rng.randrange(64, cap + 1)
    zsz = align_size(16 * cap)
    osz = align_size(32 + 400 + 24 + 8 * rng.randrange(0, 8))
    holes, live, zb, ob = rand_heap(zsz, osz)
    if zb is None or ob is None: return
    put_holes(holes)
    E.poke(ALLOC, sum(s for _, s in live))
    for b, s in live:
        for o in range(0, min(s, 2048), 8): E.poke(b + o, rng.getrandbits(64))
    for o in range(0, 0x800, 8): E.poke(SP + o, rng.getrandbits(64))
    # where the arguments lie: the caller's stack or the other block in use
    where = rng.choice(['stack', 'stack', 'heap'])
    base = SP + 0x40 + 8 * rng.randrange(0, 16) if where == 'stack' else ob
    it, ws, hdr = base, base + 32, base + 32 + 400
    slot = SP + 8 * rng.randrange(0, 6)
    if where == 'stack' and slot + 24 > it: slot = SP
    wsv = [(rng.getrandbits(64), rng.getrandbits(64)) for _ in range(25)]
    zsv = [(rng.getrandbits(64), rng.getrandbits(64)) for _ in range(ln)]
    for k, (x, y) in enumerate(wsv): E.poke(ws + 16 * k, x); E.poke(ws + 16 * k + 8, y)
    for k, (x, y) in enumerate(zsv): E.poke(zb + 16 * k, x); E.poke(zb + 16 * k + 8, y)
    E.poke(hdr, cap); E.poke(hdr + 8, zb); E.poke(hdr + 16, ln)
    u = rng.random()
    if u < 0.04: s, e = 0, 1600
    elif u < 0.1: s, e = rng.randrange(0, 1601), rng.randrange(0, 1601)
    else:
        e = rng.randrange(0, 1601); s = max(0, e - rng.choice([0, 1, 2, 3, 17, 64, 65, 130]))
    E.poke(it, ws); E.poke(it + 8, hdr); E.poke(it + 16, s); E.poke(it + 24, e)
    n = max(0, e - s)
    P = align_size(16 * n) if n else 0
    tau = bcmodel.hi(holes, TOP)
    room = tau + P + 16 <= TOP
    used0 = E.peek(ALLOC)
    r = go([slot, it])
    if r == 'halt2':
        if room: fail('halt with room', s, e, holes[-3:]); return
        if n == 0 or llff.galloc((holes, used0), 16 * n, 8) is not None: fail('halt where the model allocates', s, e)
        bump('halt (no room)'); return
    if r != 'ret': fail('run', r, s, e); return
    hcap, ptr, hlen = E.peek(slot), E.peek(slot + 8), E.peek(slot + 16)
    want = [e_mul(*(wsv[j % 25] if MUT else wsv[j // 64]), *zsv[j % 64]) for j in range(s, e)]
    if hlen != n or hcap < hlen: fail('header', s, e, hcap, hlen); return
    for k, w in enumerate(want):
        if (E.peek(ptr + 16 * k), E.peek(ptr + 16 * k + 8)) != w: fail('element', s, e, k); return
    if n:
        g = llff.galloc((holes, used0), 16 * n, 8)
        if g is None: fail('returned where the model fails', s, e); return
        p, (hs2, used2) = g
        if p != ptr or get_holes() != hs2 or E.peek(ALLOC) != used2: fail('heap', s, e); return
        if hcap != n: fail('cap', s, e, hcap); return
        if any(not (ptr + align_size(16 * n) <= b or b + z <= ptr) for b, z in live): fail('not fresh', s, e); return
        if ptr + align_size(16 * n) > tau + P: fail('drift', s, e); return
    else:
        if hcap != 0 or get_holes() != holes or E.peek(ALLOC) != used0: fail('empty', s, e, hcap); return
    for a in E.written:
        ok = (STACKLIM <= a < SP or slot <= a < slot + 24 or ALLOC <= a < ALLOC + 48 or
              (BOT <= a < TOP and not any(b <= a < b + z for b, z in live)))
        if not ok: fail('frame', s, e, hex(a)); return
    for a in E.read:
        if not in_window(a): fail('read outside the windows', hex(a)); return
    bump('ok %s %s' % (where, 'empty' if n == 0 else 'full' if n == 1600 else 'part'))


for _ in range(N): one()
print('wk1_nextweights N=%d seed=%d mut=%d:' % (N, SEED, MUT), ' '.join('%s=%d' % kv for kv in sorted(stats.items())))

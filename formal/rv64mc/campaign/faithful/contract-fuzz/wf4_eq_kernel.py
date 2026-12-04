# Random-state fuzz of `eq_kernel`'s cut predicates (`ProofF/Multilinear/EqKernel/Cut.lean`, the twins
# `contracts/f4ek.py`) and of `EqKernelC` itself (`field_f3.EqKernelC`), from constructed states with adversarial
# placements (WFcommon rule 16), reaching what the fixtures never do: the slot and the point touching on either side,
# the slot at the caller's `sp`, the point at the caller's `sp` or at the stack window's end, the slot inside a block in
# use (beside or touching the point in one block, both orders), the point in the static data, an empty point with a
# dangling pointer, heaps with interior holes (pad blocks freed before the call), points of 59 to 63 coordinates
# (`capacity_overflow`) and of 27 to 58 (the buffer's allocation fails), heaps without room for the buffer or, at 9 or
# 10 coordinates, for the `Scaled` table beside it (a stop, or a return where first fit finds an interior hole).
# States whose slot overlaps the point (or lies in a heap hole) are built too, and must fail `Pre`.
#
#   python3 -I wf4_eq_kernel.py HERE ELF N SEED [MUT,...] [--adv]
#
# `--adv` (the cut review's placements, `wf4_adv.py`): table, plain and `noroom` cases only, one to three pads of 8 to
# 64 KiB of which most are freed (so `bO` and the table land in interior holes and the free leaves the top), and
# `tau` above the top by 0 to 30000 bytes.
#
# Where `Pre` holds, each cut of `f4ek.CUTS` is checked at its label through a shim of capture's state (`Shim`: the
# registers, memory, the blocks in use tracked at each allocator entry and return, the heap's top, the frame with the
# entry registers and the snapshot; `FrameW` from the words written so far, against `HeapW` with the slot as `Out`).
# Per case also: a stop only without `Room` for `eqKernelP n` (`stop_exact`), else a return with `EqKernelC`'s post
# (the result's `Vec`, the point unchanged, the blocks in use the entry's and the result's, the top at most `tau + D`),
# `RetAt` exactly once, `HdAt` once per coordinate, `PlAt` or the table loop once per pass. Visits are tabulated per
# cut and shape.
import sys, random, time
ADV = '--adv' in sys.argv
if ADV:
    sys.argv.remove('--adv')
HERE = sys.argv[1]; ELF = sys.argv[2]; N = int(sys.argv[3]); SEED = int(sys.argv[4])
sys.path.insert(0, HERE)
import emu, emu_fast
from llff import align_size
from contracts import common
if len(sys.argv) > 5:
    common.MUT.update(sys.argv[5].split(','))
from contracts import f4ek

BOT = 0x20000000; TOP = 0x78000000; SP = 0xbfff0000; STACKLIM = 0xb0000000; RET = 0x80000000
ALLOC = 0xa0002008; SELF = ALLOC + 8; STAT = 48
EK = 0x80013960; AFF = 0x80000c3c; DEALLOC = 0x800009a4
ARR = SP + 0x400; EDGE = 0xc0000000; STATIC_PT = 0xa0004000
PLACES = ['heap', 'heap', 'stack', 'touch_after', 'touch_before', 'slot_sp', 'pt_sp', 'edge', 'slot_heap',
          'one_block', 'static', 'overlap', 'overlap_heap', 'slot_hole']
KINDS = ['ok'] * 8 + ['table', 'table', 'big', 'huge', 'noroom', 'notab']
if ADV:
    KINDS = ['table', 'table', 'ok', 'noroom']
M64 = (1 << 64) - 1
rng = random.Random(SEED)
stats, cutstats = {}, {}


class Emu(emu_fast.FastEmu):
    def get_bytes(self, a, n):
        out, end = bytearray(), a + n
        while a < end:
            o = a & 4095
            k = min(4096 - o, end - a)
            out += self.page(a >> 12)[o:o + k]
            a += k
        return bytes(out)


E = Emu(ELF)
E.windows = True
E.code_lo, E.code_hi = 0x80000000, 0x80040000


def bump(k): stats[k] = stats.get(k, 0) + 1


def fail(*a):
    print('FAIL', *a, flush=True); bump('FAIL')


def go(pc, args, limit=400_000_000, entry=None):
    E.x = [rng.getrandbits(64) for _ in range(32)]; E.x[0] = 0; E.x[2] = SP
    for i, v in enumerate(args): E.x[10 + i] = v
    saved = list(E.x)
    if entry is not None:
        saved[1] = RET
        entry(list(saved))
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


def empty_heap():
    E.poke(ALLOC, 0); E.poke(SELF, 0); E.poke(SELF + 16, BOT); E.poke(SELF + 24, TOP); E.poke(SELF + 32, 0)
    E.poke(SELF + 8, BOT); E.poke(BOT, TOP - BOT); E.poke(BOT + 8, 0)


def holes():
    hs = []; pnt = E.peek(SELF + 8)
    while pnt: hs.append((pnt, E.peek(pnt))); pnt = E.peek(pnt + 8)
    return hs


def hi():
    return next((a for a, z in holes() if a + z == TOP), TOP)


live = {}


def alloc(n):
    sret = SP + 0x2000
    r = go(AFF, [sret, SELF, 8, n])
    if r != 'ret' or not E.peek(sret + 8): return None
    p, z = E.peek(sret), E.peek(sret + 16)
    E.poke(ALLOC, E.peek(ALLOC) + z)
    live[p] = align_size(n)
    return p


def free(p):
    z = live.pop(p)
    if go(DEALLOC, [SELF, p, 8, z]) != 'ret': sys.exit('pad free')
    E.poke(ALLOC, E.peek(ALLOC) - z)


class Cap:
    def __init__(self): self.live = {b: (z, 0) for b, z in live.items()}

    def block_at(self, a):
        for b, (z, q) in self.live.items():
            if b <= a < b + z: return b, z, q
        return None


class Call:
    def __init__(self, regs):
        self.regs, self.sp, self.emu, self.cap, self.bad = regs, SP, E, Cap(), []
        self.con = f4ek.EqKernelCutC()
        self.region = lambda p, n: '-'


class Frame:
    def __init__(self, call):
        self.seq0, self.sp, self.regs, self.cons = 1, SP, call.regs, [call]


class Shim:
    """What `f4ek`'s cut predicates read of `capture.py`'s state."""
    def __init__(self, frame, live0, slot):
        self.stack, self.errs, self.pend, self.live0, self.slot = [frame], [], {}, live0, slot
        self.live = {b: (z, 0) for b, z in live.items()}

    x = property(lambda self: E.x)
    hi = property(lambda self: hi())

    def __getattr__(self, k): return getattr(E, k)

    def frame_bad(self):
        """`FrameW (HeapW env live [] (SlotOut 24))`: the words written outside the callee's stack, the slot, the
        allocator's static and the heap outside the entry's blocks in use."""
        bad = []
        for w in E.written:
            if STACKLIM <= w < SP or self.slot <= w < self.slot + 24 or ALLOC <= w < ALLOC + STAT:
                continue
            if BOT <= w < TOP and not any(b <= w < b + z for b, z in self.live0.items()):
                continue
            bad.append(w)
        return bad

    def on_aff(self, em):
        self.pend[em.x[1]] = (em.x[10], em.x[2])

    def on_ret(self, em, ra):
        res, sp = self.pend.get(ra, (None, None))
        if res is None or em.x[2] != sp: return
        del self.pend[ra]
        if E.peek(res + 8): self.live[E.peek(res)] = (E.peek(res + 16), 1)

    def on_dealloc(self, em):
        b, z = em.x[11], align_size(em.x[13])
        if self.live.get(b, (None,))[0] != z: self.errs.append('deallocate %x+%d: not in use' % (b, z))
        self.live.pop(b, None)


def put_e(p, n):
    for k in range(n):
        E.poke(p + 16 * k, rng.getrandbits(64)); E.poke(p + 16 * k + 8, rng.getrandbits(64))


def case():
    E.reset(); live.clear(); empty_heap()
    kind = rng.choice(KINDS)
    if kind == 'ok':
        n = rng.choice([0, 1, 1, 2, 3, 4, 5, 6, 7, 8])
    elif kind in ('table', 'notab'):
        n = rng.choice([9, 9, 10])
    elif kind == 'big':
        n = rng.randrange(59, 64)
    elif kind == 'huge':
        n = rng.randrange(27, 59)
    else:
        n = rng.randrange(0, 11)
    holes_ = rng.random() < 0.5
    if ADV:
        holes_ = True
        pads = [alloc(rng.choice([8192, 16384, 22528, 24576, 40960, 65536])) for _ in range(rng.randrange(1, 4))]
    else:
        pads = [alloc(rng.choice([16, 32, 64, 96, 160, 320, 4096]))
                for _ in range(rng.randrange(1, 4) if holes_ else 0)]
    place = rng.choice(PLACES)
    sz = 16 * n
    slot, pt = SP + 0x40, ARR
    if place == 'heap':
        pt = alloc(sz) if n else 8
    elif place == 'touch_after':
        slot, pt = ARR, ARR + 24
    elif place == 'touch_before':
        pt, slot = ARR, ARR + sz
    elif place == 'slot_sp':
        slot, pt = SP, SP + 24
    elif place == 'pt_sp':
        pt, slot = SP, SP + sz + 8 * rng.randrange(0, 3)
    elif place == 'edge':
        pt = EDGE - sz
    elif place == 'slot_heap':
        sb = alloc(24 + 8 * rng.randrange(0, 4))
        slot = sb + 8 * rng.randrange(0, (live[sb] - 24) // 8 + 1)
        pt = alloc(sz) if n else 8
    elif place == 'one_block':
        blk = alloc(24 + sz + 8 * rng.randrange(0, 3))
        if rng.random() < 0.5:
            slot, pt = blk, blk + 24
        else:
            pt, slot = blk, blk + sz
    elif place == 'static':
        pt = STATIC_PT
    elif place == 'overlap':
        pt = ARR
        slot = ARR + 8 * rng.randrange(0, max(2 * n - 2, 1)) if n else ARR
    elif place == 'overlap_heap':
        blk = alloc(24 + sz)
        pt = blk
        slot = blk + 8 * rng.randrange(0, max(2 * n - 2, 1)) if n else blk
    elif place == 'slot_hole':
        h = alloc(64)
        pt = alloc(sz) if n else 8
        free(h); slot = h
    if n == 0 and rng.random() < 0.5:
        pt = rng.choice([1, 8, 0xdead0, 0xfffffffffffffff8, EDGE])   # an empty slice's pointer, dangling
    if n and pt is not None:
        put_e(pt, n)
    for p_ in pads:
        if rng.random() < (0.85 if ADV else 0.7): free(p_)
    D = align_size(16 << n) if n < 64 else 1 << 70
    if kind == 'noroom':
        alloc(max(TOP - hi() - rng.randrange(16, max(D, 32), 16), 16))
    elif kind == 'notab':
        alloc(TOP - hi() - D - rng.choice([16, 32, 64, 1024, f4ek.TAB - 16]))
    if pt is None:
        bump('skipped (no room for the point)'); return
    regs = [0] * 32
    regs[2], regs[10], regs[11], regs[12] = SP, slot, pt, n
    call = Call(regs); call.tau = hi() + (rng.choice([0, 0, 8, 16, 4096, 30000]) if ADV else 0)
    pre = call.con.pre(call)
    tag = '%s n%s %s%s' % (kind, n if n < 11 else '>10', place, ' holes' if holes_ else '')
    if pre is not None:
        bump('excluded (%s) %s' % (pre, place)); return
    if place in ('overlap', 'overlap_heap', 'slot_hole') and n:
        fail('Pre holds at an overlapping or freed slot', tag); return
    live0 = dict(live)
    shim = Shim(Frame(call), live0, slot)
    hk, seen = {}, {}

    def add(pc, fn): hk.setdefault(pc, []).append(fn)
    for name, (_m, pc, pred) in f4ek.CUTS.items():
        def chk(em, name=name, pred=pred):
            call.bad = shim.frame_bad()
            res = pred(shim)
            cutstats[(name, tag)] = cutstats.get((name, tag), 0) + 1
            seen[name] = seen.get(name, 0) + 1
            if res is not None: shim.errs.append('cut %s: %s' % (name, res))
        add(pc, chk)
    add(DEALLOC, shim.on_dealloc)

    def on_aff(em):
        shim.on_aff(em)
        ra = em.x[1]
        if ra in hk: sys.exit('allocator return on a hooked pc %x' % ra)
        E.hooks[ra] = lambda em2, ra=ra: shim.on_ret(em2, ra)
    hk[AFF] = [on_aff]
    E.hooks = {pc: (fs[0] if len(fs) == 1 else (lambda em, fs=fs: [f(em) for f in fs])) for pc, fs in hk.items()}

    def entry(rs):
        call.regs[:] = rs; call.regs[2] = SP
        call.data = call.con.snap(call) if n < 20 else ([], dict(v={}))
    r = go(EK, [slot, pt, n], entry=entry)
    E.hooks = {}
    for e_ in shim.errs[:3]: fail(e_, tag)
    if r == 'halt2':
        res = call.con.stop(call, E.x, None)
        if res is not None: fail('stop: ' + res, tag); return
        bump('%s: stop without Room' % kind); return
    if r != 'ret':
        fail('run', r, tag); return
    if kind in ('big', 'huge'):
        fail('returns where the buffer cannot fit', tag); return
    res = call.con.post(call, None)
    if res is not None: fail('post: ' + res, tag); return
    want = dict(live0)
    for b, z in call.con.bufs(call, None): want[b] = z
    if {b: v[0] for b, v in shim.live.items()} != want: fail('the blocks in use on return', tag); return
    if hi() > call.tau + D: fail('the top above tau + D on return', tag); return
    if shim.frame_bad(): fail('frame on return', tag); return
    if seen.get('ek-ret') != 1 or seen.get('ek-hd', 0) != n or seen.get('ek-lt', 0) != n:
        fail('visits ret %s hd %s lt %s' % (seen.get('ek-ret'), seen.get('ek-hd'), seen.get('ek-lt')), tag); return
    if seen.get('ek-pl', 0) != min(n, 8) or seen.get('ek-tl', 0) != sum(1 << k for k in range(8, n)):
        fail('visits pl %s tl %s' % (seen.get('ek-pl'), seen.get('ek-tl')), tag); return
    bump('%s: ret n%d' % (kind, n))


t0 = time.time()
for _ in range(N): case()
print('N', N, 'seed', SEED, 'adv' if ADV else '', 'mut ' + ','.join(sorted(common.MUT)) if common.MUT else '',
      sorted(stats.items()),
      '%.0fs' % (time.time() - t0))
names = sorted({k[0] for k in cutstats})
print('cut visits:', ', '.join('%s %d' % (nm, sum(v for (a, _), v in cutstats.items() if a == nm)) for nm in names))
print('shapes with visits:', len({k[1] for k in cutstats}))
print('rc=%d' % (1 if stats.get('FAIL') else 0))
sys.exit(1 if stats.get('FAIL') else 0)

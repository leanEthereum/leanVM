# Random-state fuzz of `multilinear_eval::<E>`'s cut predicates (`ProofF/Multilinear/MultilinearEvalE/Cut.lean`, the
# twins `contracts/f5mle.py`) and of `MultilinearEvalEC` itself (`field_f3.MultilinearEvalEC`), from constructed
# states with adversarial placements (WFcommon rule 16), reaching what the fixtures never do: table passes (a half
# length of at least 256, so 9 to 11 coordinates; at 11 the third table pass runs after two frees), the `Err` result (a
# table whose length is not `2^n`, an empty table, 64 or more coordinates, its word checked by `ErrWordOk`), the slot
# touching the table or the point on either side, the slot at the caller's
# `sp`, a slice at the caller's `sp` or at the stack window's end, the slot inside a block in use (with both slices in
# that one block, either order), a slice in the static data, an empty slice with a dangling pointer, heaps with
# interior holes (pads freed before the call), heaps without room for the copy or, at 9 or 10 coordinates, for the
# `Scaled` table beside it (a stop, or a return where first fit finds an interior hole). States whose slot overlaps a
# slice (or lies in a heap hole) are built too, and must fail `Pre`.
#
#   python3 -I wf5_mle.py HERE ELF N SEED [MUT,...] [--adv]
#
# `--adv`: table, plain and `noroom` cases only, one to three pads of 8 to 64 KiB of which most are freed (so `bO` and
# the table land in interior holes and the free leaves the top), and `tau` above the top by 0 to 30000 bytes.
#
# Where `Pre` holds, each cut of `f5mle.CUTS` is checked at its label through a shim of capture's state (`Shim`: the
# registers, memory, the blocks in use tracked at each allocator entry and return, the heap's top, the frame with the
# entry registers and the snapshot; `FrameW` from the words written so far, against `HeapW` with the slot as `Out`).
# Per case also: a stop only without `Room` for `multilinearEvalEP` (`stop_exact`), else a return with
# `MultilinearEvalEC`'s post (`ResultEAtH`, both slices unchanged, the blocks in use the entry's), `RetAt` exactly
# once, and where the sizes pass `FnAt` once, `HdAt` and `LtAt` once per coordinate, `PlAt` once per plain pass, `TlAt`
# once per step of each table pass. Visits are tabulated per cut.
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
from contracts import f5mle

BOT = 0x20000000; TOP = 0x78000000; SP = 0xbfff0000; STACKLIM = 0xb0000000; RET = 0x80000000
ALLOC = 0xa0002008; SELF = ALLOC + 8; STAT = 48
MLE = f5mle.BASE; AFF = 0x80000c3c; DEALLOC = 0x800009a4
ARR = SP + 0x400; EDGE = 0xc0000000; STATIC_A = 0xa0004000
PLACES = ['heap', 'heap', 'stack', 'touch_after', 'touch_before', 'slot_sp', 'tab_sp', 'pt_sp', 'edge',
          'slot_heap', 'one_block', 'static', 'overlap_t', 'overlap_p', 'overlap_heap', 'slot_hole']
KINDS = ['ok'] * 8 + ['table', 'table', 'table', 'err_len', 'err_len', 'err_n', 'noroom', 'notab']
if ADV:
    KINDS = ['table', 'table', 'ok', 'noroom']
M64 = (1 << 64) - 1
rng = random.Random(SEED)
stats, cutstats = {}, {}


E = emu_fast.FastEmu(ELF)
E.windows = True
E.code_lo, E.code_hi = 0x80000000, 0x80040000


def bump(k): stats[k] = stats.get(k, 0) + 1


def fail(*a):
    print('FAIL', *a, flush=True); bump('FAIL')


def go(pc, args, limit=600_000_000, entry=None):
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
        self.con = f5mle.MleCutC()
        self.region = lambda p, n: '-'


class Frame:
    def __init__(self, call):
        self.seq0, self.sp, self.regs, self.cons = 1, SP, call.regs, [call]


class Shim:
    """What `f5mle`'s cut predicates read of `capture.py`'s state."""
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
        n = rng.choice([0, 0, 1, 1, 2, 3, 4, 5, 6, 7, 8])
    elif kind == 'table':
        n = rng.choice([9, 9, 10, 11])
    elif kind == 'notab':
        n = rng.choice([9, 9, 10])
    elif kind == 'err_n':
        n = rng.randrange(64, 70)
    else:
        n = rng.randrange(0, 11)
    t = 1 << n if n < 64 else rng.choice([0, 1, 2, 4])
    if kind == 'err_len':
        t = rng.choice([0, t - 1, t + 1, 2 * t, t // 2, 3]) if t > 1 else rng.choice([0, 2, 3])
    holes_ = rng.random() < 0.5
    if ADV:
        holes_ = True
        pads = [alloc(rng.choice([8192, 16384, 22528, 24576, 40960, 65536])) for _ in range(rng.randrange(1, 4))]
    else:
        pads = [alloc(rng.choice([16, 32, 64, 96, 160, 320, 4096]))
                for _ in range(rng.randrange(1, 4) if holes_ else 0)]
    place = rng.choice(PLACES)
    st, sp_ = 16 * t, 16 * n
    slot, tab, pt = SP + 0x40, ARR, ARR + st + 8 * rng.randrange(0, 3)
    if place == 'heap':
        tab = alloc(st) if t else 8
        pt = alloc(sp_) if n else 8
    elif place == 'touch_after':
        slot, tab = ARR, ARR + 24
        pt = tab + st
    elif place == 'touch_before':
        pt, tab = ARR, ARR + sp_
        slot = tab + st
    elif place == 'slot_sp':
        slot, tab = SP, SP + 24
        pt = tab + st
    elif place == 'tab_sp':
        tab = SP
        pt = SP + st
        slot = pt + sp_
    elif place == 'pt_sp':
        pt = SP
        slot = SP + sp_
        tab = slot + 24
    elif place == 'edge':
        tab = EDGE - st
        pt = tab - sp_ - 16
    elif place == 'slot_heap':
        sb = alloc(24 + 8 * rng.randrange(0, 4))
        slot = sb + 8 * rng.randrange(0, (live[sb] - 24) // 8 + 1)
        tab = alloc(st) if t else 8
        pt = alloc(sp_) if n else 8
    elif place == 'one_block':
        blk = alloc(24 + st + sp_ + 8 * rng.randrange(0, 3))
        if rng.random() < 0.5:
            slot, tab, pt = blk, blk + 24, blk + 24 + st
        else:
            tab, pt, slot = blk, blk + st, blk + st + sp_
    elif place == 'static':
        if rng.random() < 0.5:
            tab = STATIC_A
        else:
            pt = STATIC_A
    elif place == 'overlap_t':
        slot = tab + 8 * rng.randrange(0, max(2 * t - 2, 1)) if t else tab
    elif place == 'overlap_p':
        slot = pt + 8 * rng.randrange(0, max(2 * n - 2, 1)) if n else pt
    elif place == 'overlap_heap':
        blk = alloc(24 + st)
        tab = blk
        slot = blk + 8 * rng.randrange(0, max(2 * t - 2, 1)) if t else blk
        pt = alloc(sp_) if n else 8
    elif place == 'slot_hole':
        h = alloc(64)
        tab = alloc(st) if t else 8
        pt = alloc(sp_) if n else 8
        free(h); slot = h
    if t == 0 and rng.random() < 0.5:
        tab = rng.choice([1, 8, 0xdead0, 0xfffffffffffffff8, EDGE])   # an empty slice's pointer, dangling
    if n == 0 and rng.random() < 0.5:
        pt = rng.choice([1, 8, 0xdead0, 0xfffffffffffffff8, EDGE])
    if tab is None or pt is None:
        bump('skipped (no room for a slice)'); return
    if t:
        put_e(tab, t)
    if n:
        put_e(pt, n)
    for p_ in pads:
        if rng.random() < (0.85 if ADV else 0.7): free(p_)
    D = align_size(16 * t)
    if kind == 'noroom':
        alloc(max(TOP - hi() - rng.randrange(16, max(D, 32), 16), 16))
    elif kind == 'notab':
        alloc(TOP - hi() - D - rng.choice([16, 32, 64, 1024, f5mle.TAB - 16]))
    regs = [0] * 32
    regs[2], regs[10], regs[11], regs[12], regs[13], regs[14] = SP, slot, tab, t, pt, n
    call = Call(regs); call.tau = hi() + (rng.choice([0, 0, 8, 16, 4096, 30000]) if ADV else 0)
    pre = call.con.pre(call)
    tag = '%s n%d t%d %s%s' % (kind, n, t, place, ' holes' if holes_ else '')
    if pre is not None:
        bump('excluded (%s) %s' % (pre, place)); return
    if place in ('overlap_t', 'overlap_heap') and t or place == 'overlap_p' and n or place == 'slot_hole':
        fail('Pre holds at an overlapping or freed slot', tag); return
    live0 = dict(live)
    shim = Shim(Frame(call), live0, slot)
    hk, seen = {}, {}

    def add(pc, fn): hk.setdefault(pc, []).append(fn)
    for name, (_m, pc, pred) in f5mle.CUTS.items():
        def chk(em, name=name, pred=pred):
            call.bad = shim.frame_bad()
            res = pred(shim)
            cutstats[name] = cutstats.get(name, 0) + 1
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
        call.data = call.con.snap(call)
    r = go(MLE, [slot, tab, t, pt, n], entry=entry)
    E.hooks = {}
    for e_ in shim.errs[:3]: fail(e_, tag)
    ok = n < 64 and t == 1 << n
    if r == 'halt2':
        res = call.con.stop(call, E.x, None)
        if res is not None: fail('stop: ' + res, tag); return
        bump('%s: stop without Room' % kind); return
    if r != 'ret':
        fail('run', r, tag); return
    res = call.con.post(call, None)
    if res is not None: fail('post: ' + res, tag); return
    if {b: v[0] for b, v in shim.live.items()} != live0: fail('the blocks in use on return', tag); return
    if shim.frame_bad(): fail('frame on return', tag); return
    halves = [1 << (n - k - 1) for k in range(n)] if ok else []
    want = {'mle-ret': 1, 'mle-fn': 1 if ok else 0, 'mle-hd': len(halves), 'mle-lt': len(halves),
            'mle-pl': sum(1 for h in halves if h < 256), 'mle-in': sum(h for h in halves if h < 256),
            'mle-tl': sum(h for h in halves if h >= 256)}
    got = {k: seen.get(k, 0) for k in want}
    if got != want:
        fail('visits %s, want %s' % (got, want), tag); return
    bump('%s: ret %s' % (kind, 'n%d' % n if ok else 'Err'))


t0 = time.time()
for _ in range(N): case()
print('N', N, 'seed', SEED, 'adv' if ADV else '', 'mut ' + ','.join(sorted(common.MUT)) if common.MUT else '',
      sorted(stats.items()), '%.0fs' % (time.time() - t0))
print('cut visits:', ', '.join('%s %d' % (nm, v) for nm, v in sorted(cutstats.items())))
print('rc=%d' % (1 if stats.get('FAIL') else 0))
sys.exit(1 if stats.get('FAIL') else 0)

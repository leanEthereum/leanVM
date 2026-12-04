# Unit fuzz of wave T5's `RingSwitchC` (`Shared/Contracts/RingSwitch.lean`) from random states, including those the
# fixtures never reach: the result slot and the transcript placed adversarially (adjacent to the header, `s`, the
# transcript or the `Proof`, on the stack or inside a heap block in use; overlapping one of them, where the `Pre`
# fails), the transcript unchecked or checked (a random nonce, or one ground to pass), the stream exhausted (`Err`),
# a waiting ground challenge (`absorb`'s panic), an empty `s`, an empty point (capacity zero, no block), and a heap
# so full that an allocation fails. The reference and the `Pre` are `contracts/t3rs.py`'s.
#
#   python3 -I wt3_ringswitch.py HERE ELF MODE N SEED [MUT]
#
# Modes: `rand` (every case above but the full heap), `room` (the heap full to `X` bytes below its top). Per case,
# where the `Pre` holds: the stop exactly where the reference panics or without `Room` for `ringSwitchP |s|`
# (`a0 = 2`), else the return and the post (the slot's tag; the target, the `RingWeight`'s point the entry's header
# and elements, its coefficients `(64, kb, 64)` and the Model's; the transcript at the Model's state, its proof
# where it was; on `Err` the niche and `ErrWordOk` at `slot`, `t3rs.err_word`); the hole list after the call (`Ok`:
# the entry's less `kb`, which ends by `tau + ringSwitchD`; `Err`: the entry's plus the point's block); every
# doubleword written in the stack, `Out`, the allocator's static or the heap outside the blocks in use not owned; the
# ABI's registers; `GrindAt`'s `x10` at label 23. Where the `Pre` fails, the outcome is tabulated (`excluded ...`).
# MUT=1 switches on `rs-post-target`, `rs-stop-nofail` and `rs-grind-err` (the last checked here at label 23); any
# other MUT is a comma-separated list of mutation names.
#
# Where the `Pre` holds, every cut predicate of `t3rs.CUTS` is checked at its label as `capture.py --cut` does, through
# a shim (`Shim`: the registers, memory, the blocks in use tracked at each allocator entry and return, the top of the
# heap, and a frame with the entry registers and the contract's snapshot); visits are tabulated per cut and shape
# (`|s|` empty, 1 to 9, 64 or other; the transcript checked or not). Mode `cuts` draws `|s|` from those classes.
import sys, random, time, copy
HERE = sys.argv[1]; ELF = sys.argv[2]; MODE = sys.argv[3]; N = int(sys.argv[4]); SEED = int(sys.argv[5])
sys.path.insert(0, HERE)
import emu, emu_fast
from llff import align_size
from contracts import common, t2, t3rs
if len(sys.argv) > 6 and sys.argv[6] == '1':
    common.MUT.update({'rs-post-target', 'rs-stop-nofail', 'rs-grind-err'})
elif len(sys.argv) > 6:
    common.MUT.update(sys.argv[6].split(','))
MUT = common.MUT

BOT = 0x20000000; TOP = 0x78000000; SP = 0xbfff0000; STACKLIM = 0xb0000000; RET = 0x80000000
ALLOC = 0xa0002008; SELF = ALLOC + 8; STAT = 48
RS = 0x80014fe0; AFF = 0x80000c3c; DEALLOC = 0x800009a4
M64 = (1 << 64) - 1
rng = random.Random(SEED)
E = emu_fast.FastEmu(ELF)
stats = {}
cutstats = {}


def bump(k): stats[k] = stats.get(k, 0) + 1


def fail(*a):
    print('FAIL', MODE, *a, flush=True); bump('FAIL')


def go(pc, args, limit=30_000_000, entry=None):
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


def free_set():
    """The free bytes, as merged ranges."""
    rs = sorted((a, a + z) for a, z in holes() if z)
    out = []
    for lo, hi_ in rs:
        if out and out[-1][1] == lo: out[-1] = (out[-1][0], hi_)
        else: out.append((lo, hi_))
    return out


def merged(rs):
    out = []
    for lo, hi_ in sorted(r for r in rs if r[1] > r[0]):
        if out and out[-1][1] >= lo: out[-1] = (out[-1][0], max(out[-1][1], hi_))
        else: out.append((lo, hi_))
    return out


def minus(rs, lo, hi_):
    out = []
    for a, b in rs:
        if b <= lo or hi_ <= a: out.append((a, b))
        else:
            if a < lo: out.append((a, lo))
            if hi_ < b: out.append((hi_, b))
    return out


live = {}


def alloc(n):
    sret = SP + 0x10
    r = go(AFF, [sret, SELF, 8, n])
    if r != 'ret' or not E.peek(sret + 8): return None
    p, z = E.peek(sret), E.peek(sret + 16)
    E.poke(ALLOC, E.peek(ALLOC) + z)
    live[p] = align_size(n)
    return p


def put_elems(a, xs):
    for k, (lo, hi_) in enumerate(xs): E.poke(a + 16 * k, lo); E.poke(a + 16 * k + 8, hi_)


def rnd_e():
    return (rng.getrandbits(64), rng.getrandbits(64))


class Cap:
    def __init__(self): self.live = {b: (z, 0) for b, z in live.items()}

    def block_at(self, a):
        for b, (z, q) in self.live.items():
            if b <= a < b + z: return b, z, q
        return None


class Call:
    def __init__(self, regs):
        self.regs, self.sp, self.emu, self.cap = regs, SP, E, Cap()


SEQ = [0]


class Frame:
    def __init__(self, d):
        SEQ[0] += 1
        self.seq0, self.sp, self.regs = SEQ[0], SP, None
        c = type('CC', (), {})()
        c.con, c.data = t3rs.RingSwitchC(), d
        self.cons = [c]


class Shim:
    """What `t3rs`'s cut predicates read of `capture.py`'s state: `x`, memory, `live` (each block in use,
    its size from the allocator's result), `hi` (the top hole's start), `stack[-1]` (the call's frame)."""
    def __init__(self, frame):
        self.stack, self.live, self.errs = [frame], {b: (z, 0) for b, z in live.items()}, []
        self.pend = {}

    x = property(lambda self: E.x)
    hi = property(lambda self: hi())

    def __getattr__(self, k): return getattr(E, k)  # memory reads: `peek`, `rb`, `get_bytes`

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


def shape(ns, tr):
    sz = 'empty' if ns == 0 else 's1-9' if ns < 10 else 's64' if ns == 64 else 'sother'
    return '%s %s' % (sz, 'checked' if E.rb(tr + 352) & 1 else 'unchecked')


def put_transcript(tr, q, kind):
    for k in range(25): E.poke(tr + 24 + 8 * k, rng.getrandbits(64))
    np_ = rng.randrange(0, 5)
    for k in range(4):
        for o in (0, 8, 16): E.poke(tr + 224 + 24 * k + o, rng.getrandbits(64))
    E.poke(tr + 320, np_)
    E.poke(tr, 1 if kind == 'panic' else 0); E.poke(tr + 8, rng.getrandbits(64)); E.poke(tr + 16, rng.getrandbits(64))
    ln = 0 if kind == 'short' else rng.randrange(1, 4)
    cap = ln + rng.randrange(0, 2)
    buf = alloc(16 * cap) if cap else 8
    put_elems(buf, [rnd_e() for _ in range(ln)])
    E.poke(q, cap); E.poke(q + 8, buf); E.poke(q + 16, ln)
    E.poke(q + 24, 0); E.poke(q + 32, 8); E.poke(q + 40, 0)
    off = ln if kind == 'short' else rng.randrange(0, ln)
    E.poke(tr + 328, q); E.poke(tr + 336, off); E.poke(tr + 344, 0)
    checked = 1 if kind in ('checked', 'ground') else rng.choice([0, 0, 1]) if kind == 'short' else 0
    E.poke(tr + 352, checked | (rng.getrandbits(56) << 8))
    if kind == 'ground':
        # a nonce whose proof of work passes the 13-bit mask
        t = t2.read_transcript(E, tr)
        a = buf + 16 * off
        for _ in range(60000):
            E.poke(a, rng.getrandbits(64)); E.poke(a + 8, rng.getrandbits(64))
            tt = copy.deepcopy(t)
            try:
                if t2.grind_ref(E, tt, 13) == 'ok': return True
            except (t2.Panic, IndexError):  # the `Proof` laid over the ground tag or the transcript (`Pre` fails)
                return False
        return False
    return True


def layout(objs, arena, size):
    """Place `objs` (name, bytes) in `[arena, arena + size)` in random order, each 8-aligned, the gap to the last
    zero (adjacent) or random; maybe one object shifted onto its predecessor (an overlap)."""
    order = list(objs); rng.shuffle(order)
    pos, at = {}, arena + 8 * rng.randrange(0, 8)
    for name, n in order:
        pos[name] = at
        at += n + rng.choice([0, 0, 8, 8 * rng.randrange(1, 32)])
    if rng.random() < 0.15:
        name = rng.choice([nm for nm, _ in order[1:]] or [order[0][0]])
        k = [nm for nm, _ in order].index(name)
        if k:
            prev, pn = order[k - 1]
            pos[name] = pos[prev] + 8 * rng.randrange(0, max(1, pn // 8))
    return pos if at <= arena + size else None


def gather(a, n):
    return [(E.peek(a + 16 * k), E.peek(a + 16 * k + 8)) for k in range(n)]


def frame_ok(outs, own):
    for w in E.written:
        if STACKLIM <= w < SP or any(lo <= w < hi_ for lo, hi_ in outs) or ALLOC <= w < ALLOC + STAT:
            continue
        if BOT <= w < TOP and not any(b <= w < b + s for b, s in live.items() if (b, s) not in own):
            continue
        return hex(w)
    return None


def case(room_mode, cuts_mode=False):
    E.reset(); empty_heap(); live.clear()
    for _ in range(rng.randrange(0, 4)):
        alloc(rng.randrange(1, 400))
    kind = rng.choice(['ok', 'ok', 'ok', 'checked', 'ground', 'short', 'panic'] if not room_mode else ['ok'])
    if cuts_mode: kind = rng.choice(['ok', 'ok', 'ground', 'short', 'panic'])
    npt = rng.choice([0, 0, rng.randrange(1, 13)])
    cap = 0 if npt == 0 and rng.random() < 0.5 else npt + rng.randrange(0, 3)
    pbuf = alloc(16 * cap) if cap else 8
    point = [rnd_e() for _ in range(npt)]
    if cap: put_elems(pbuf, point)
    ns = rng.choice([0, 0, rng.randrange(1, 5), rng.randrange(1, 25)] if not cuts_mode else
                    [0, rng.randrange(1, 10), 64])
    s = [rnd_e() for _ in range(ns)]
    objs = [('slot', 64), ('hdr', 24), ('tr', 360), ('proof', 48), ('s', 16 * ns)]
    on_stack = rng.random() < 0.5
    size = 0x1400
    arena = SP + 0x100 if on_stack else alloc(size)
    pos = None
    while pos is None:
        pos = layout(objs, arena, size)
    slot, hdr, tr, q, sp_ = (pos[k] for k in ('slot', 'hdr', 'tr', 'proof', 's'))
    if ns == 0 and rng.random() < 0.5:
        sp_ = rng.choice([8, rng.getrandbits(64) & ~7])
    E.poke(hdr, cap); E.poke(hdr + 8, pbuf); E.poke(hdr + 16, npt)
    put_elems(sp_, s) if ns else None
    if not put_transcript(tr, q, kind):
        bump('ground not found'); return
    # the `Proof` may overlap `s` or the header (all read only): the reference reads them as laid out
    s = gather(sp_, ns)
    cap, pbuf, npt = E.peek(hdr), E.peek(hdr + 8), E.peek(hdr + 16)
    point = gather(pbuf, min(npt, 64)) if cap else []
    if room_mode:
        top = hi()
        x = rng.randrange(0, t3rs.rs_p(ns) + 0x800) // 8 * 8
        if TOP - top - x > 0x100:
            alloc(TOP - top - x - 0x40)
    regs = [0] * 32
    regs[2], regs[10], regs[11], regs[12], regs[13], regs[14] = SP, slot, hdr, sp_, ns, tr
    pre = t3rs.RingSwitchC().pre(Call(regs))
    tcopy = copy.deepcopy(t2.read_transcript(E, tr))
    want, m = t3rs.ring_switch_ref(E, tcopy, s)
    hdr0 = E.get_bytes(hdr, 24)
    proof0 = E.peek(tr + 328)
    free0, tau = free_set(), hi()
    own = [(pbuf, align_size(16 * cap))] if cap else []
    seen = {}

    def at23(em):
        seen['x10'] = em.x[10]
    hk = {}

    def add(pc, fn): hk.setdefault(pc, []).append(fn)
    add(t3rs.L(23), at23)
    shim = None
    if pre is None:
        call = Call(regs); call.tau = tau
        frame = Frame(t3rs.RingSwitchC().snap(call))
        shim = Shim(frame)
        sh = shape(ns, tr)
        for name, (_m, pc, pred) in t3rs.CUTS.items():
            def chk(em, name=name, pred=pred):
                res = pred(shim)
                k = (name, sh)
                cutstats[k] = cutstats.get(k, 0) + 1
                if res is not None: shim.errs.append('cut %s: %s' % (name, res))
            add(pc, chk)
        add(AFF, shim.on_aff)
        add(DEALLOC, shim.on_dealloc)

        def on_aff(em):
            shim.on_aff(em)
            ra = em.x[1]
            if ra in hk: sys.exit('allocator return on a hooked pc %x' % ra)
            E.hooks[ra] = lambda em2, ra=ra: shim.on_ret(em2, ra)
        hk[AFF] = [on_aff]
    E.hooks = {pc: (fs[0] if len(fs) == 1 else (lambda em, fs=fs: [f(em) for f in fs])) for pc, fs in hk.items()}

    def entry(rs):
        if shim: shim.stack[-1].regs = rs
    r = go(RS, [slot, hdr, sp_, ns, tr], entry=entry)
    E.hooks = {}
    if shim and shim.errs:
        for e_ in shim.errs[:3]: fail(e_, want, 'ns %d' % ns)
    tag = '%s%s' % (want, ' room' if room_mode else '')
    if pre is not None:
        bump('excluded (%s): %s' % (pre.split(':')[0], 'ret' if r == 'ret' else r.split(':')[0]))
        return
    if 'x10' in seen:
        if (seen['x10'] == M64) != (want == 'ok'):
            fail('GrindAt x10', want); return
        if want == 'err' and 'rs-grind-err' in MUT:
            fail('GrindAt: mutated, a panic wanted'); return
    if r == 'halt2':
        if want == 'panic' and 'rs-stop-nofail' not in MUT:
            bump('ok panic stop'); return
        if not common.room(tau, t3rs.rs_p(ns)):
            bump('ok stop, no Room'); return
        fail('stop with Room', want, ns); return
    if want == 'panic':
        fail('no stop where absorb panics', r); return
    if r != 'ret':
        fail('run', r, want); return
    t_ = E.peek(slot + 16)
    w = frame_ok([(slot, slot + 64), (tr, tr + 360)], own)
    if w:
        fail('frame', w); return
    if want == 'err':
        if t_ != M64: fail('Ok where the Model fails'); return
        w = t3rs.err_word(E.peek(slot), 'rs-errword-low')
        if w: fail(w); return
        if free_set() != merged(free0 + ([(pbuf, pbuf + align_size(16 * cap))] if cap else [])):
            fail('Err: the hole list', 'cap %d pbuf %x kind %s' % (cap, pbuf, kind),
                 [(hex(a), hex(b)) for a, b in free0][:6], [(hex(a), hex(b)) for a, b in free_set()][:6],
                 {k: hex(v) for k, v in pos.items()}, sorted((hex(b), z) for b, z in live.items())); return
        bump('ok ' + tag); return
    if t_ == M64:
        fail('Err where the Model succeeds', kind); return
    tg = m['target']
    if 'rs-post-target' in MUT: tg = (tg[0] ^ 1, tg[1])
    if (E.peek(slot), E.peek(slot + 8)) != tg:
        fail('target', 'ns %d npt %d cap %d stack %d' % (ns, npt, cap, on_stack),
             {k: hex(v - arena) for k, v in pos.items()}, hex(sp_)); return
    if E.get_bytes(slot + 16, 24) != hdr0 or (cap and gather(pbuf, npt) != point):
        fail('the RingWeight point'); return
    kc, kb, kl = E.peek(slot + 40), E.peek(slot + 48), E.peek(slot + 56)
    if (kc, kl) != (64, 64) or gather(kb, 64) != m['coefs']:
        fail('the coefficients'); return
    r_ = t3rs.tr_eq(E, tr, m['states'][16])
    if r_ or E.peek(tr + 328) != proof0:
        fail(r_ or 'the proof pointer'); return
    if free_set() != minus(free0, kb, kb + align_size(1024)):
        fail('Ok: the hole list'); return
    if kb + align_size(1024) > tau + t3rs.RS_D:
        fail('Ok: kb above tau + D'); return
    bump('ok %s%s%s' % (tag, ' s empty' if not ns else '', ' stack' if on_stack else ' heap'))


t0 = time.time()
for _ in range(N):
    if MODE == 'rand': case(False)
    elif MODE == 'room': case(True)
    elif MODE == 'cuts': case(False, True)
    else: sys.exit('mode?')
for sh in sorted({k[1] for k in cutstats}):
    print('cut visits, %s:' % sh, ', '.join('%s %d' % (n, cutstats[(n, sh)]) for n in t3rs.CUTS if (n, sh) in cutstats))
print(MODE, N, 'seed', SEED, 'mut' if MUT else '', sorted(stats.items()), '%.0fs' % (time.time() - t0), flush=True)

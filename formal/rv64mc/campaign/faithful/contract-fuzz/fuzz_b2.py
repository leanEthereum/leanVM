# Wave B2's random-state fuzzer (`WFcommon.md` 5), modelled on `fuzz_b1.py`: runs one function of the faithful image
# from a random state meeting its Lean `Pre` (canonical heaps, near-full heaps, empty and boundary arguments) and checks
# the Lean post against the references of `contracts/bus_b2.py`, the frame against `HeapW` (the stack below `SP`, the
# `Out` slot, the allocator's static, heap bytes in no block in use at entry or in an owned one), the heap post (the
# blocks in use on return are the entry's without exactly the freed ones, plus exactly the returned ones, each fresh
# or owned and ending at most `tau + D`) and the exact stop (`a0 = 2` only without `Room` at `P` or where `Fail`).
# It reaches what the fixtures never do: `n = 0` and clones in `from_elem::<Vec<Form>>`, every drop with blocks to
# free, failed allocations, `Bytecode::evaluate`'s `Err` and panic, closure 2's panic. Standard library only.
#
#   python3 -I fuzz_b2.py ELF MODE N SEED [MUTATION]
#
# MODE: from_elem_form, from_elem_forms, bus_layout, framework, selectors, drop_claims, drop_bus_layout, drop_sides,
# evaluate, ts_alias (`table_sumcheck` with its heights on the transcript's cursor: the `Pre` twin must refuse it),
# ts_bound (`table_sumcheck`'s bound-carrying twin at `n = 0`; `ts-bound-align0` and `ts-bound-low` must be flagged).
# MUTATION: `stop-loose` accepts no stop, `post-off` perturbs each reference, `frame-tight` drops `Out` from
# the write set, `P-low` lowers each peak by 16 (a call with exactly that much room then stops where the Lean
# contract would forbid it), and a `b2-...` mutation of `contracts/bus_b2.py` switches that reference's mutation on.
import sys, os, random
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import emu
from llff import align_size
from bcmodel import hi
from contracts import bus_b2 as B

ELF, MODE, N, SEED = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
MUT = sys.argv[5] if len(sys.argv) > 5 else ''
BOT, TOP, ALLOC, SELF = 0x20000000, 0x78000000, 0xa0002008, 0xa0002010
SP, STACKLIM, RET = 0xbfff0000, 0xb0000000, 0x80000000
rng = random.Random(SEED)
E = emu.Emu(ELF)
F = {}
for line in open(os.path.join(HERE, '../../../Rv64mc/GenF/index.tsv')).read().splitlines()[1:]:
    mod, _, addr = line.split('\t')[:3]
    F[mod] = int(addr, 16)
ENTRY = {k: v[0].modules[0] for k, v in B.ALL.items()}
if MUT.startswith('b2-') or MUT.startswith('ts-bound'):
    from contracts.common import MUT as CMUT
    CMUT.add(MUT)
stats = {}


def bump(k):
    stats[k] = stats.get(k, 0) + 1


def fail(*a):
    print('FAIL', MODE, *a)
    bump('FAIL')


def heap(sizes, full=False):
    """A canonical heap holding blocks of `sizes` (each a multiple of 8, at least 16) among random others: the blocks
    in use and holes tile `[BOT, TOP)`, no two holes adjacent. Returns the holes, the blocks in use and the
    addresses of the asked blocks."""
    live, holes, addrs, a, lasthole = [], [], [], BOT, False
    want = list(sizes) + [None] * rng.randrange(0, 5)
    rng.shuffle(want)
    for s in want:
        if not lasthole and rng.random() < 0.5:
            g = 8 * rng.randrange(2, 30)
            holes.append((a, g)); a += g
        s2 = s if s is not None else 8 * rng.randrange(2, 40)
        live.append((a, s2))
        if s is not None:
            addrs.append((s, a))
        a += s2
        lasthole = False
    gap = rng.choice([0, 16, 24, 40, 96, 128, 256, 512]) if full else rng.choice([1 << 20, TOP - a])
    if gap < TOP - a:
        live.append((a, TOP - gap - a))
    if gap:
        holes.append((TOP - gap, gap))
    order = [None] * len(sizes)
    used = set()
    for i, s in enumerate(sizes):
        for j, (s2, p) in enumerate(addrs):
            if j not in used and s2 == s:
                used.add(j); order[i] = p
                break
    return holes, live, order


def put(holes, live, em=None):
    em = em or E
    em.poke(SELF + 0, 0); em.poke(SELF + 16, BOT); em.poke(SELF + 24, TOP); em.poke(SELF + 32, 0)
    nxt = SELF + 8
    for a, s in holes:
        em.poke(nxt, a); em.poke(a, s); em.poke(a + 8, 0); nxt = a + 8
    em.poke(nxt, 0)
    em.poke(ALLOC, sum(s for _, s in live))


def holes_now():
    hs, p = [], E.peek(SELF + 8)
    while p and len(hs) < 10000:
        hs.append((p, E.peek(p))); p = E.peek(p + 8)
    return hs


def merge(iv):
    out = []
    for a, z in sorted(iv):
        if out and a <= out[-1][1]:
            out[-1][1] = max(out[-1][1], a + z)
        else:
            out.append([a, a + z])
    return [tuple(x) for x in out]


def minus(xs, ys):
    """The merged intervals of `xs` (as `(start, end)`) without those of `ys`."""
    out = []
    for a, e in xs:
        cur = a
        for c, d in ys:
            if d <= cur or c >= e:
                continue
            if c > cur:
                out.append((cur, c))
            cur = max(cur, d)
        if cur < e:
            out.append((cur, e))
    return out


def overlaps(b, iv):
    return any(b[0] < e and a < b[0] + b[1] for a, e in iv)


def top_of(holes):
    """The heap's top (`hi`, as `fuzz_b1.py` reads it)."""
    return hi(holes, TOP)


def go(pc, args, stack=()):
    E.x = [rng.getrandbits(64) for _ in range(32)]
    E.x[0], E.x[2] = 0, SP
    for k, v in enumerate(args):
        E.x[[10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31][k]] = v
    for k, v in enumerate(stack):
        E.poke(SP + 8 * k, v)
    saved = list(E.x)
    E.written, E.steps = set(), 0
    try:
        E.run(pc, RET, limit=20000000)
    except emu.Halt:
        return 'halt%d' % E.x[10]
    except emu.Fault as e:
        return 'fault:%s' % e
    if any(E.x[k] != saved[k] for k in [2, 8, 9] + list(range(18, 28))):
        return 'abi'
    return 'ret'


class C:
    """A stand-in for `capture.Call`, so that the references of `contracts/bus_b2.py` run unchanged."""

    def __init__(self, regs, live):
        self.regs, self.sp, self.emu, self.data = regs, SP, E, None
        self.cap = type('cap', (), {})()
        self.cap.live = {p: (s, 0) for p, s in live}


def in_block(bs, a):
    return any(b <= a < b + s for b, s in bs)


def check(name, holes, live, out, own, P, D, failm, r, want_bufs=None, want_freed=None):
    """The stop, the frame and the heap post; returns True on a checked return."""
    tau = top_of(holes)
    if MUT == 'P-low':
        P = max(0, P - 16)
    room = tau + P + 16 <= TOP
    if r.startswith('halt'):
        if MUT == 'stop-loose' or r != 'halt2' or (room and not failm):
            fail(name, 'stop', r, 'room' if room else 'no room', failm, P)
        else:
            bump('stop ok' + (' (fail)' if failm else ''))
        return False
    if r != 'ret':
        fail(name, 'run', r)
        return False
    if failm:
        fail(name, 'returned where the Model fails')
        return False
    for a in E.written:
        heap_ok = BOT <= a < TOP and (not in_block(live, a) or in_block(own, a))
        if not (STACKLIM <= a < SP or (out(a) and MUT != 'frame-tight') or ALLOC <= a < ALLOC + 48 or heap_ok):
            fail(name, 'frame', hex(a))
            return False
    hs = merge(holes_now())
    if any(overlaps(b, hs) for b in live if b not in own):
        fail(name, 'a block it does not own was freed')
        return False
    gone = [b for b in own if overlaps(b, hs)]
    if any(not any(a <= b[0] and b[0] + b[1] <= e for a, e in hs) for b in gone):
        fail(name, 'an owned block partly freed')
        return False
    if want_freed is not None and sorted(gone) != sorted(want_freed):
        fail(name, 'freed', gone, want_freed)
        return False
    used = minus([(BOT, TOP)], hs)
    new = minus(used, merge([b for b in live if b not in gone]))
    if want_bufs is not None and new != merge(want_bufs):
        fail(name, 'returned blocks', new, want_bufs)
        return False
    for a, e in new:
        if e > tau + D:
            fail(name, 'drift', hex(a), e - a, D)
            return False
    return True


def poke_e(a, e):
    E.poke(a, e[0]); E.poke(a + 8, e[1])


def rand_e():
    return (rng.getrandbits(64), rng.getrandbits(64))


def post(con, c):
    msg = con.post(c, E.x)
    if msg is None and MUT == 'post-off':
        msg = 'post-off'
    return msg


# ---- from_elem::<Form> ----
def t_from_elem_form():
    E.reset()
    ecap = rng.choice([0, 0, 1, 3])
    holes, live, (eb,) = heap([align_size(40 * ecap) if ecap else 16], full=rng.random() < 0.4)
    put(holes, live)
    slot, el = SP + 8 * rng.randrange(0, 4), SP + 64 + 8 * rng.randrange(0, 4)
    E.poke(el, ecap); E.poke(el + 8, eb if ecap else 8); E.poke(el + 16, 0)
    regs = [0] * 32
    regs[10], regs[11] = slot, el
    con = B.FromElemFormC()
    c = C(regs, live)
    if con.pre(c):
        return fail('pre', con.pre(c))
    c.data = con.snap(c)
    r = go(F[ENTRY['from_elem_form']], [slot, el])
    P = con.P(c)
    if not check('fef', holes, live, lambda a: slot <= a < slot + 24, [], P, P, False, r,
                 want_bufs=[(E.peek(slot + 8), align_size(72))], want_freed=[]):
        return
    m = post(con, c)
    if m:
        return fail('post', m)
    bump('ok ecap=%d' % min(ecap, 1))


# ---- from_elem::<Vec<Form>> ----
def t_from_elem_forms():
    E.reset()
    k = rng.choice([0, 0, 1, 2, 3, 5])
    cap = k + rng.choice([0, 0, 1, 2])
    fcaps = [rng.choice([0, 0, 0, 1, 2]) for _ in range(k)]
    sizes = ([align_size(24 * cap)] if cap else []) + [align_size(40 * fc) for fc in fcaps if fc]
    holes, live, addrs = heap(sizes, full=rng.random() < 0.4)
    put(holes, live)
    it = iter(addrs)
    ptr = next(it) if cap else 8
    for j in range(k):
        fc = fcaps[j]
        f = ptr + 24 * j
        E.poke(f, fc); E.poke(f + 8, next(it) if fc else 8); E.poke(f + 16, 0)
    n = rng.choice([0, 0, 1, 2, 3, 6])
    slot, el = SP + 8 * rng.randrange(0, 4), SP + 64 + 8 * rng.randrange(0, 4)
    E.poke(el, cap); E.poke(el + 8, ptr); E.poke(el + 16, k)
    regs = [0] * 32
    regs[10], regs[11], regs[12] = slot, el, n
    con = B.FromElemFormsC()
    c = C(regs, live)
    if con.pre(c):
        return fail('pre', con.pre(c))
    c.data = con.snap(c)
    be = c.data[0]
    r = go(F[ENTRY['from_elem_forms']], [slot, el, n])
    P = con.P(c)
    if not check('fefs', holes, live, lambda a: slot <= a < slot + 24, be, P, P, False, r,
                 want_bufs=con.bufs(c, E.x), want_freed=be if n == 0 else []):
        return
    m = post(con, c)
    if m:
        return fail('post', m, n, k)
    bump('ok n=%s k=%s' % (min(n, 2), min(k, 1)))


# ---- bus_layout ----
def t_bus_layout():
    E.reset()
    nb = rng.choice([0, 0, 1, 2, 5])
    holes, live, addrs = heap([align_size(48 * nb)] if nb else [], full=rng.random() < 0.4)
    put(holes, live)
    fw = rng.choice([[], [0, rng.randrange(0, 12), rng.randrange(0, 12)]])
    fp = SP + 512 if fw else rng.choice([8, 16])
    for j, v in enumerate(fw):
        E.poke(fp + 8 * j, v)
    bp = addrs[0] if nb else 8
    for j in range(nb):
        E.poke(bp + 48 * j + 24, rng.randrange(0, 14))
    slot = SP + 8 * rng.randrange(0, 8)
    regs = [0] * 32
    regs[10:15] = [slot, fp, len(fw), bp, nb]
    con = B.BusLayoutC()
    c = C(regs, live)
    if con.pre(c):
        return fail('pre', con.pre(c))
    c.data = con.snap(c)
    r = go(F[ENTRY['bus_layout']], [slot, fp, len(fw), bp, nb])
    P = con.P(c)
    if not check('bl', holes, live, lambda a: slot <= a < slot + 56, [], P, P, False, r,
                 want_bufs=con.bufs(c, E.x), want_freed=[]):
        return
    m = post(con, c)
    if m:
        return fail('post', m)
    bump('ok fw=%d nb=%d' % (len(fw), min(nb, 1)))


# ---- closure 2 ----
def t_framework():
    E.reset()
    wl = rng.choice([0, 2, 3, 4, 5, 16, 16])
    wc = wl + rng.choice([0, 0, 3])
    holes, live, addrs = heap([s for s in [align_size(16 * wc) if wc else 0, align_size(32)] if s],
                              full=rng.random() < 0.3)
    put(holes, live)
    wp = addrs[0] if wc else 8
    mp = addrs[-1]
    ws = [rand_e() for _ in range(wl)]
    for j, e in enumerate(ws):
        poke_e(wp + 16 * j, e)
    poke_e(mp, rand_e()); poke_e(mp + 16, rand_e())
    capt, wh, mh = SP + 256, SP + 320, SP + 352
    E.poke(wh, wc); E.poke(wh + 8, wp); E.poke(wh + 16, wl)
    E.poke(mh, 2); E.poke(mh + 8, mp); E.poke(mh + 16, 2)
    es = [SP + 400 + 16 * j for j in range(3)]
    for a in es:
        poke_e(a, rand_e())
    for j, v in enumerate([wh, es[0], mh, es[1], es[2]]):
        E.poke(capt + 8 * j, v)
    args = [SP + 8 * rng.randrange(0, 8), capt] + [rng.getrandbits(64) for _ in range(6)]
    regs = [0] * 32
    regs[10:18] = args
    con = B.FrameworkC()
    c = C(regs, live)
    if con.pre(c):
        return fail('pre', con.pre(c))
    c.data = con.snap(c)
    failm = con.ref(c) is None
    r = go(F[ENTRY['framework']], args)
    slot = args[0]
    if not check('fw', holes, live, lambda a: slot <= a < slot + 24, [], align_size(48), align_size(48), failm, r,
                 want_bufs=con.bufs(c, E.x), want_freed=[]):
        return
    m = post(con, c)
    if m:
        return fail('post', m)
    bump('ok')


# ---- from_iter with closure 3 ----
def t_selectors():
    E.reset()
    n = rng.choice([0, 0, 1, 2, 4])
    pl = rng.choice([0, 1, 3, 6, 9])
    holes, live, addrs = heap([s for s in [align_size(16 * n) if n else 0, align_size(16 * pl) if pl else 0] if s],
                              full=rng.random() < 0.4)
    put(holes, live)
    it = iter(addrs)
    s = next(it) if n else rng.choice([8, 16])
    pp = next(it) if pl else 8
    for j in range(n):
        E.poke(s + 16 * j, rng.randrange(0, pl + 1)); E.poke(s + 16 * j + 8, rng.getrandbits(64))
    for j in range(pl):
        poke_e(pp + 16 * j, rand_e())
    ph, itr = SP + 256, SP + 64
    E.poke(ph, pl); E.poke(ph + 8, pp); E.poke(ph + 16, pl)
    E.poke(itr, s); E.poke(itr + 8, s + 16 * n); E.poke(itr + 16, ph)
    slot = SP + 8 * rng.randrange(0, 4)
    regs = [0] * 32
    regs[10], regs[11] = slot, itr
    con = B.SelectorsC()
    c = C(regs, live)
    if con.pre(c):
        return fail('pre', con.pre(c))
    c.data = con.snap(c)
    r = go(F[ENTRY['selectors']], [slot, itr])
    if not check('sel', holes, live, lambda a: slot <= a < slot + 24, [], con.P(c), con.D(c), False, r,
                 want_bufs=con.bufs(c, E.x), want_freed=[]):
        return
    m = post(con, c)
    if m:
        return fail('post', m)
    bump('ok n=%d' % min(n, 1))


# ---- the drops ----
def t_drop(kind):
    E.reset()
    sizes, plan = [], None
    if kind == 'drop_claims':
        ln = rng.choice([0, 1, 2, 3])
        cap = ln + rng.choice([0, 0, 1])
        pcaps = [rng.choice([0, 1, 2, 4]) for _ in range(ln)]
        sizes = ([align_size(48 * cap)] if cap else []) + [align_size(16 * x) for x in pcaps if x]
    elif kind == 'drop_bus_layout':
        caps = [rng.choice([0, 1, 3, 5]) for _ in range(2)]
        sizes = [align_size(16 * x) for x in caps if x]
    else:
        st = rng.randrange(0, 4)
        en = rng.randrange(st, 4)
        scaps = [rng.choice([0, 3, 5]) for _ in range(3)]
        sizes = [align_size(16 * scaps[j]) for j in range(st, en) if scaps[j]]
    holes, live, addrs = heap(sizes)
    put(holes, live)
    it = iter(addrs)
    a = SP + 64 + 8 * rng.randrange(0, 8)
    if kind == 'drop_claims':
        ptr = next(it) if cap else 8
        E.poke(a, cap); E.poke(a + 8, ptr); E.poke(a + 16, ln)
        for j, x in enumerate(pcaps):
            E.poke(ptr + 48 * j, x); E.poke(ptr + 48 * j + 8, next(it) if x else 8)
        con = B.DropVecColumnClaimC()
    elif kind == 'drop_bus_layout':
        for j, x in enumerate(caps):
            E.poke(a + 24 * j, x); E.poke(a + 24 * j + 8, next(it) if x else 8)
        con = B.DropBusLayoutC()
    else:
        E.poke(a, st); E.poke(a + 8, en)
        for j in range(3):
            x = scaps[j]
            t = a + 16 + 80 * j
            E.poke(t, x); E.poke(t + 8, next(it) if (x and st <= j < en) else rng.choice([8, BOT + 16]))
        con = B.DropSidesC()
    regs = [0] * 32
    regs[10] = a
    c = C(regs, live)
    if con.pre(c):
        return fail('pre', con.pre(c))
    c.data = con.snap(c)
    own = c.data
    r = go(F[ENTRY[kind]], [a])
    if not check(kind, holes, live, lambda x: False, own, 0, 0, False, r, want_bufs=[], want_freed=own):
        return
    bump('ok freed=%d' % min(len(own), 2))


# ---- Bytecode::evaluate ----
def t_evaluate():
    E.reset()
    n = rng.choice([0, 1, 2, 3, 4, 5])
    ln = 1 << n if rng.random() < 0.8 else (1 << n) + rng.choice([1, 2])
    nblocks = max(1, (1 << n) // (1 << min(n, 14)))
    nblocks = rng.choice([nblocks, nblocks, nblocks + 1, max(0, nblocks - 1)])
    blocks = []
    for _ in range(nblocks):
        ms = []
        for _ in range(rng.choice([0, 1, 2, 3])):
            npos = rng.choice([1, 2, 3])
            lim = (1 << min(n, 14)) + (1 if rng.random() < 0.15 else 0)
            ms.append((rng.getrandbits(64), [rng.randrange(0, lim) for _ in range(npos)]))
        blocks.append(ms)
    sizes = [align_size(24 * nblocks)] if nblocks else []
    for ms in blocks:
        if ms:
            sizes.append(align_size(32 * len(ms)))
        for _, ps in ms:
            sizes.append(align_size(2 * len(ps)))
    sizes.append(align_size(16 * max(n, 1)))
    holes, live, addrs = heap(sizes, full=rng.random() < 0.4)
    put(holes, live)
    it = iter(addrs)
    bh = SP + 1024
    op = next(it) if nblocks else 8
    E.poke(bh, nblocks); E.poke(bh + 8, op); E.poke(bh + 16, nblocks); E.poke(bh + 24, ln)
    for j, ms in enumerate(blocks):
        mp = next(it) if ms else 8
        E.poke(op + 24 * j, len(ms)); E.poke(op + 24 * j + 8, mp); E.poke(op + 24 * j + 16, len(ms))
        for i, (w, ps) in enumerate(ms):
            pp = next(it)
            m = mp + 32 * i
            E.poke(m, w); E.poke(m + 8, len(ps)); E.poke(m + 16, pp); E.poke(m + 24, len(ps))
            for q, p in enumerate(ps):
                E.store(pp + 2 * q, 2, p, track=False)
    ptp = next(it)
    for j in range(n):
        poke_e(ptp + 16 * j, rand_e())
    slot = SP + 8 * rng.randrange(0, 8)
    regs = [0] * 32
    regs[10:14] = [slot, bh, ptp if n else rng.choice([8, ptp]), n]
    con = B.EvaluateC()
    c = C(regs, live)
    if con.pre(c):
        return fail('pre', con.pre(c))
    c.data = con.snap(c)
    kind = B.evaluate_ref(*c.data)[0]
    r = go(F[ENTRY['evaluate']], regs[10:14])
    if not check('ev', holes, live, lambda a: slot <= a < slot + 24, [], con.P(c), 0, kind == 'panic', r,
                 want_bufs=[], want_freed=[]):
        return
    m = post(con, c)
    if m:
        return fail('post', m, kind)
    bump('ok %s' % kind)


# ---- table_sumcheck with its heights inside the transcript ----
def t_ts_alias():
    """`TableSumcheckPre`'s apartness (review of wave B2's proof): one table (opcode 0, no constraints), the point of
    length 1, and the heights slice `[1]` placed on the transcript's `stream_offset` word (offset 336), equal to 1.
    `sumcheck` (one round, count 4) reads three scalars, so the re-read height is 4 and the code stops at
    `slice_index_fail` with room, while the Model fails nowhere (the stream holds enough scalars, the sponge no
    ground challenge, the transcript is unchecked, so no row and no terminal runs before the stop). The `Pre` twin
    must refuse the state; with `b2-ts-apart` it accepts it and the stop is flagged."""
    E.reset()
    ns = rng.choice([4, 6, 8])
    sizes = [80, 16, 48, 16 * ns]
    holes, live, (tp, ep, qp, sp_) = heap(sizes)
    put(holes, live)
    E.poke(tp + 72, 0)
    poke_e(ep, rand_e())
    for j in range(ns):
        poke_e(sp_ + 16 * j, rand_e())
    E.poke(qp, ns); E.poke(qp + 8, sp_); E.poke(qp + 16, ns)
    E.poke(qp + 24, 0); E.poke(qp + 32, 8); E.poke(qp + 40, 0)
    tr = SP + 0x400
    for k in range(0, 360, 8):
        E.poke(tr + k, 0)
    E.poke(tr + 328, qp)
    E.poke(tr + 336, 1)
    slot = SP + 0x100
    t = rand_e()
    stack = (1, t[0], t[1], tr)
    for k, v in enumerate(stack):
        E.poke(SP + 8 * k, v)
    regs = [0] * 32
    regs[10:18] = [slot, tp, 1, tr + 336, 1, 8, 0, 8]
    regs[28:32] = [0, 8, 0, ep]
    con = B.TableSumcheckC()
    c = C(regs, live)
    why = con.pre(c)
    if why:
        if why == 'heights apart from the transcript':
            return bump('pre refuses heights on the transcript')
        return fail('pre', why)
    c.data = con.snap(c)
    P = con.P(c)
    r = go(F[ENTRY['table_sumcheck']], [regs[k] for k in (10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31)], stack)
    check('ts-alias', holes, live, lambda a: slot <= a < slot + 24 or tr <= a < tr + 360, [], P, P, False, r)
    bump('ran %s' % r)


# ---- table_sumcheck's bound-carrying twin on zero sizes ----
def t_ts_bound():
    """`capture.py --bound`'s twin (`bus_b2.TsBound`) where the fixtures never go: allocations the code skips for a
    zero size. One table of opcode 0 with height 0 (or no table at all), so `n = 0`, under `capture.Cap`, which
    tracks the frames the twin charges. The twin must hold; with `ts-bound-align0` (each skipped allocation charged
    `alignSize 0 = 16`, the parts' stops before `2bbe759086`) the return's check must flag the call."""
    import capture
    capture.BOUND, capture.BOUND_HOOK = True, B.TsBound()
    B.WIDTH_SEEN.update(enumerate(B.TABLE_WIDTHS))
    con = B.TableSumcheckC()
    cap = capture.Cap(ELF, capture.funcs(), [con], False, [], True)
    cap.load_input([0])
    tn = 1 if 'ts-bound-low' in MUT else rng.choice([0, 1, 1, 1])  # no table: no positive charge to lower
    ns = 13 + rng.randrange(0, 4)
    sizes = [80, 16, 48, 16 * ns, 16]
    holes, live, (tp, ep, qp, sp_, hp) = heap(sizes)
    put(holes, live, cap)
    cap.holes, cap.live, cap.order = list(holes), {}, {}
    for q, (b, z) in enumerate(sorted(live)):
        cap.live[b], cap.order[q] = (z, q), b
    cap.starts, cap.seq, cap.used = sorted(cap.live), len(live), sum(z for _, z in live)
    cap.hi = top_of(holes)
    cap.poke(tp + 72, 0)
    cap.poke(hp, 0)
    for j in range(ns):
        cap.poke(sp_ + 16 * j, rng.getrandbits(64)); cap.poke(sp_ + 16 * j + 8, rng.getrandbits(64))
    cap.poke(ep, rng.getrandbits(64)); cap.poke(ep + 8, rng.getrandbits(64))
    cap.poke(qp, ns); cap.poke(qp + 8, sp_); cap.poke(qp + 16, ns)
    cap.poke(qp + 24, 0); cap.poke(qp + 32, 8); cap.poke(qp + 40, 0)
    tr = SP + 0x400
    for k in range(0, 360, 8):
        cap.poke(tr + k, 0)
    cap.poke(tr + 328, qp)
    slot = SP + 0x100
    stack = (1, rng.getrandbits(64), rng.getrandbits(64), tr)
    for k, v in enumerate(stack):
        cap.poke(SP + 8 * k, v)
    cap.x = [rng.getrandbits(64) for _ in range(32)]
    cap.x[0], cap.x[2] = 0, SP
    args = [slot, tp, tn, hp, tn, 8, 0, 8, 0, 8, 0, ep]
    for k, v in enumerate(args):
        cap.x[[10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31][k]] = v
    try:
        cap.run(F[ENTRY['table_sumcheck']], RET, 20000000)
        cap.ret(RET)
        r = 'ret'
    except emu.Halt:
        r = 'halt%d' % cap.x[10]
    except emu.Fault as e:
        r = 'fault:%s' % e
    bump('ran %s tables %d' % (r, tn))
    res = cap.cres.get(con.name, {})
    if res.get('pre_fail') or res.get('fail'):
        return fail('ts-bound contract', res.get('first'))
    if cap.st['bound: table_sumcheck calls'] != 1:
        return fail('ts-bound', 'the twin did not run')
    bound = [e for e in cap.errs if e.startswith('bound:')]
    other = [e for e in cap.errs if not e.startswith('bound:')]
    if other:
        return fail('ts-bound shadow', other[:3])
    if 'ts-bound-align0' in MUT or 'ts-bound-low' in MUT:
        if r != 'ret' or not bound:
            return fail('ts-bound', 'the mutation went unflagged', r)
        return bump('mutation flagged')
    if bound:
        return fail('ts-bound', bound[:3])
    bump('twin holds, %d charges' % cap.st['bound: callee charges'])


T = {'ts_bound': t_ts_bound, 'ts_alias': t_ts_alias,
     'from_elem_form': t_from_elem_form, 'from_elem_forms': t_from_elem_forms, 'bus_layout': t_bus_layout,
     'framework': t_framework, 'selectors': t_selectors, 'evaluate': t_evaluate,
     'drop_claims': lambda: t_drop('drop_claims'), 'drop_bus_layout': lambda: t_drop('drop_bus_layout'),
     'drop_sides': lambda: t_drop('drop_sides')}
for _ in range(N):
    T[MODE]()
print('fuzz_b2 %s n=%d seed=%d mutation=%s: %s' % (MODE, N, SEED, MUT or '-', ' '.join(
    '%s=%d' % kv for kv in sorted(stats.items()))))

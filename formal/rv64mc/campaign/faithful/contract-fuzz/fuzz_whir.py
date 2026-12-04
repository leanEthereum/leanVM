# The random-state fuzzer of wave W1's contracts (`contracts/whir.py`, `WFcommon.md` 5): each function is called
# directly at its entry (`Rv64mc/GenF/index.tsv`) on a random machine state meeting its `Pre`, under `capture.Cap`'s
# hooks and shadow `llff` heap: the post, the frame (`HeapW`, or `StackW` for shape `none`), the heap post, drift,
# peak and the stop of a call that halts (`con.stop`: `a0 = 2` only without `Room` for `P`, or for `FoldRowC` where
# the Model fails) are `capture.py`'s checks. Added here: every load and store inside a window (`inWindow`), `sp`
# restored, and a halt only inside the call.
# Standard library only.
#
#   python3 -I fuzz_whir.py FN N SEED [--mutate NAME] [--elf PATH]
#
# FN among lanes, at, roots, config, queries, foldrow, duplex.
#
# The heap: a random history of `llff` allocations and frees from the empty heap (the objects the call reads are
# blocks of it), sometimes a filler block that leaves only `gap` bytes above the top (no `Room`); `tau` is the top
# (any larger `tau` weakens every check). The caller's stack is above `SP`, the callee's below; the result slots are 8-aligned in the caller's
# stack; arguments live in the caller's stack, in blocks in use, or in the input region.
import sys, os, random, collections
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import emu, llff, capture, bcmodel
from llff import align_size
from contracts.common import BOT, TOP, ALLOC, STACKLIM, STACKTOP, INPUT, MUT, in_window
from contracts import whir, whir2

SELF = ALLOC + 8
SP = 0xbff00000
RET = 0x80000000            # the return sentinel: `_start`, never reached again
M64 = (1 << 64) - 1
FNS = {'lanes': 'LanesOfC', 'at': 'SubspaceAtC', 'roots': 'SubspaceRootsC', 'config': 'DeriveConfigC',
       'queries': 'SampleQueriesC', 'foldrow': 'FoldRowC', 'duplex': 'DuplexC', 'glued': 'GluedEvalC',
       'novel': 'NovelEvalC'}


class FCap(capture.Cap):
    def __init__(self, elf, con):
        super().__init__(elf, capture.funcs(), [con], False, [])
        self.con = con
        self.cres = {}
        self.badwin = []

    def load(self, a, n):
        a &= M64
        if not in_window(a, n) and len(self.badwin) < 4:
            self.badwin.append('load %x' % a)
        return super().load(a, n)

    def store(self, a, n, v, track=True):
        if track and not in_window(a & M64, n) and len(self.badwin) < 4:
            self.badwin.append('store %x' % (a & M64))
        super().store(a, n, v, track)

    def setup(self, holes, live):
        """Memory empty but for the allocator's static (`holes`, `used`) and the shadow heap (`live` in order)."""
        cres = self.cres
        self.load_input([])
        self.cres = cres
        self.holes = list(holes)
        self.live, self.order, self.starts = {}, {}, []
        for q, (a, s) in enumerate(live):
            self.live[a] = (s, q)
            self.order[q] = a
        self.starts = sorted(self.live)
        self.used, self.seq = sum(s for _, s in live), len(live)
        self.hi = bcmodel.hi(self.holes, TOP)
        self.badwin = []
        self.poke(ALLOC, self.used)
        self.poke(SELF, 0)
        self.poke(SELF + 16, BOT)
        self.poke(SELF + 24, TOP)
        self.poke(SELF + 32, 0)
        nxt = SELF + 8
        for a, s in holes:
            self.poke(nxt, a)
            self.poke(a, s)
            nxt = a + 8
        self.poke(nxt, 0)
        assert self.mem_holes() == self.holes
        self.check_canon()


class Gen:
    def __init__(self, rng):
        self.rng = rng

    def heap(self, named):
        """A random heap holding a block of each size in `named` (bytes, before `alignSize`): `(holes, live,
        addrs, tau)`, `addrs[i]` the block of `named[i]`."""
        rng = self.rng
        holes, live, addrs = [(BOT, TOP - BOT)], [], [None] * len(named)
        todo = list(range(len(named)))
        rng.shuffle(todo)
        for _ in range(rng.randrange(0, 12)):
            if todo and rng.random() < 0.4:
                i = todo.pop()
                r = llff.allocate(holes, named[i], 8)
                holes = r[2]
                live.append((r[0], r[1]))
                addrs[i] = r[0]
            elif live and rng.random() < 0.4:
                k = rng.randrange(len(live))
                a, s = live[k]
                if a in addrs:
                    continue
                holes = llff.deallocate(holes, BOT, TOP, a, s)
                live.pop(k)
            else:
                r = llff.allocate(holes, rng.choice([16, 24, 40, 64, 200, 4096]), 8)
                holes = r[2]
                live.append((r[0], r[1]))
        for i in todo:
            r = llff.allocate(holes, named[i], 8)
            holes = r[2]
            live.append((r[0], r[1]))
            addrs[i] = r[0]
        if rng.random() < 0.25:
            hi = bcmodel.hi(holes, TOP)
            gap = rng.choice([0, 16, 24, 48, 64, 136, 256, 1024, 4096, 1 << 16])
            if TOP - hi - gap >= 16:
                r = llff.allocate(holes, TOP - hi - gap, 8)
                if r is not None:
                    holes = r[2]
                    live.append((r[0], r[1]))
        tau = bcmodel.hi(holes, TOP)
        if rng.random() < 0.3:
            tau = min(TOP, tau + 8 * rng.randrange(0, 64))
        return holes, live, addrs, tau

    def word(self):
        rng = self.rng
        return rng.choice([0, 1, 2, M64, rng.getrandbits(64), rng.getrandbits(64), rng.getrandbits(8)])


def place(rng, cap, n, heap_addr, stack_lo, allow_input=True):
    """Where an object of `n` bytes goes: a block in use (`heap_addr`), the caller's stack from `stack_lo`, or the
    input region."""
    k = rng.random()
    if heap_addr is not None and k < 0.45:
        return heap_addr, 'heap'
    if allow_input and k < 0.6:
        return INPUT + 8 * rng.randrange(0, 512), 'input'
    return stack_lo, 'stack'


def fill(cap, a, words):
    for k, w in enumerate(words):
        cap.poke(a + 8 * k, w)


def put_vec(cap, a, cap_, ptr, ln):
    cap.poke(a, cap_)
    cap.poke(a + 8, ptr)
    cap.poke(a + 16, ln)


def rand_len(rng, big=300):
    return rng.choice([0, 0, 1, 1, 2, 3, 4, 5, 7, 8, 16, 31, 32, 33, 64, rng.randrange(0, big), rng.randrange(0, 20)])


# ---- the cases: each returns (pc args, sp) after laying out memory ----
def case_lanes(g, cap):
    rng = g.rng
    level = rng.choice([0, 0, 1, 2, 3, rng.getrandbits(64), 1 << 63])
    n = rand_len(rng, 600)
    holes, live, addrs, tau = g.heap([8 * n + 64])
    cap.setup(holes, live)
    sret = SP + 8 * rng.randrange(0, 8)
    row, where = place(rng, cap, 8 * n, addrs[0], SP + 128)
    if n == 0 and rng.random() < 0.5:
        row = rng.choice([8, 9, 13, sret])  # an empty row's pointer is never read: any value, even on the slot
    fill(cap, row, [rng.getrandbits(64) for _ in range(n)])
    return [sret, level, row, n], tau


def case_at(g, cap):
    rng = g.rng
    nr = rng.choice([0, 1, 2, 5, 17, 31, 32, 33, 64, rng.randrange(0, 80)])
    ni = nr if rng.random() < 0.7 else rng.randrange(0, 80)
    cr = nr + rng.choice([0, 0, 0, 1, 3, 30]) if nr or rng.random() < 0.5 else rng.choice([0, 1, 4])
    ci = ni + rng.choice([0, 0, 0, 1, 3, 30]) if ni or rng.random() < 0.5 else rng.choice([0, 1, 4])
    named = [max(8 * cr, 1), max(8 * ci, 1), 64]
    holes, live, addrs, tau = g.heap(named)
    cap.setup(holes, live)
    sret = SP + 8 * rng.randrange(0, 8)
    s, _ = place(rng, cap, 48, addrs[2], SP + 128, allow_input=False)
    rp = addrs[0] if cr else 8
    ip = addrs[1] if ci else 8
    put_vec(cap, s, cr, rp, nr)
    put_vec(cap, s + 24, ci, ip, ni)
    # an unused buffer (cap 0) still left as a block: free nothing, it is just another block in use
    fill(cap, rp, [g.word() for _ in range(nr)]) if cr else None
    fill(cap, ip, [g.word() for _ in range(ni)]) if ci else None
    return [sret, s, g.word()], tau


def case_roots(g, cap):
    rng = g.rng
    n = rng.choice(list(range(0, 70)) * 3 + [100, 127, 128, 1 << 28, 1 << 40, 1 << 61, 1 << 62, M64])
    holes, live, _, tau = g.heap([])
    cap.setup(holes, live)
    return [SP + 8 * rng.randrange(0, 8), n], tau


def case_config(g, cap):
    rng = g.rng
    if rng.random() < 0.7:
        log_n, rate = rng.randrange(0, 40), rng.randrange(0, 7)
    else:
        log_n = rng.choice([rng.getrandbits(64), M64, 1 << 63, 15, 16, 30, 31])
        rate = rng.choice([rng.getrandbits(64), M64, 0, 1, 4, 5])
    holes, live, _, tau = g.heap([])
    cap.setup(holes, live)
    return [SP + 8 * rng.randrange(0, 8), log_n, rate], tau


def rand_sponge(g, cap, a):
    rng = g.rng
    n = rng.randrange(0, 5)
    ground = rng.random() < 0.5
    cap.poke(a, 1 if ground else 0)
    cap.poke(a + 8, rng.getrandbits(64))
    cap.poke(a + 16, rng.getrandbits(64))
    fill(cap, a + 24, [rng.getrandbits(64) for _ in range(25)])
    fill(cap, a + 224, [rng.getrandbits(64) for _ in range(12)])
    cap.poke(a + 320, n)


def case_queries(g, cap):
    rng = g.rng
    holes, live, addrs, tau = g.heap([360])
    cap.setup(holes, live)
    sret = SP + 8 * rng.randrange(0, 8)
    t, _ = place(rng, cap, 360, addrs[0], SP + 128, allow_input=False)  # the sponge is written: DstOk
    rand_sponge(g, cap, t)
    k = rng.random()
    if k < 0.75:
        bl = 1 << rng.choice(list(range(0, 64)) + [1, 2, 3, 4, 5, 6] * 4)
    else:
        bl = rng.choice([3, 5, 6, 7, 12, M64, (1 << 63) + 1, rng.getrandbits(64) | 3])
    count = rng.choice(list(range(0, 12)) + [rng.randrange(0, 300), 218, 230, 1000, 1 << 40, 1 << 61, M64])
    if 'queries-pre-bl0' in MUT and rng.random() < 0.3:
        bl = 0
    return [sret, t, bl, count], tau


def case_foldrow(g, cap):
    rng = g.rng
    nr = rng.choice([0, 1, 2, 3, 4, 5, 6, 7])
    if rng.random() < 0.7:
        n = 1 << nr
    else:
        n = rng.choice([0, 1, 2, 3, 5, 6, 7, 9, 12, (1 << nr) + 1, (1 << nr) - 1, 2 << nr, rng.randrange(0, 200)])
    cp = n + rng.choice([0, 0, 0, 1, 5]) if n or rng.random() < 0.5 else rng.choice([0, 1, 4])
    holes, live, addrs, tau = g.heap([max(16 * cp, 1), max(32 * nr, 8)])
    cap.setup(holes, live)
    hdr = SP + 8 * rng.randrange(0, 8)
    ptr = addrs[0] if cp else 16
    put_vec(cap, hdr, cp, ptr, n)
    if cp:
        fill(cap, ptr, [g.word() for _ in range(2 * n)])
    rp, _ = place(rng, cap, 32 * nr, addrs[1], SP + 128)
    if nr == 0 and rng.random() < 0.5:
        rp = rng.choice([8, 9, 13, ptr])  # no rounds: the pointer is never read, any value, even in the buffer
    fill(cap, rp, [g.word() for _ in range(4 * nr)])
    return [hdr, g.word(), rp, nr], tau


def case_duplex(g, cap):
    rng = g.rng
    holes, live, addrs, tau = g.heap([328])
    cap.setup(holes, live)
    a = addrs[0] if rng.random() < 0.5 else SP + 8 * rng.randrange(0, 32)
    rand_sponge(g, cap, a)
    return [a], tau


def case_glued(g, cap):
    """`GluedWeight::evaluate` on an `Ood` weight: the point and `x` of equal or of different lengths (`eq_eval`'s
    assertion), the slot and the weight on the caller's stack, the point's buffer and `x` in blocks in use."""
    rng = g.rng
    m = rng.choice([0, 1, 2, 3, 5, 8, rng.randrange(0, 20)])
    p = m if rng.random() < 0.5 else rng.choice([0, 1, 2, 4, 9, rng.randrange(0, 20)])
    holes, live, addrs, tau = g.heap([max(16 * p, 16), max(16 * m, 16)])
    cap.setup(holes, live)
    sret = SP + 8 * rng.randrange(0, 4)
    w = SP + 64
    cap.poke(w, M64)
    put_vec(cap, w + 8, p, addrs[0], p)
    fill(cap, addrs[0], [g.word() for _ in range(2 * p)])
    fill(cap, addrs[1], [g.word() for _ in range(2 * m)])
    return [sret, w, addrs[1], m], tau


def case_novel(g, cap):
    """`novel_eval(coefficients, what)` with the free heap fragmented into small holes, so `novel_basis`'s vector
    starts in a hole and moves as it grows."""
    rng = g.rng
    nc = rng.choice([1, 2, 3, 4, 5, 8, 16, 17, 33, rng.randrange(1, 70)])
    nw = rng.choice([1, 2, 3, 4, 5, 6, 7, 8, rng.randrange(1, 12)])
    holes, live, addrs, tau = g.heap([16 * nc, 8 * nw])
    for _ in range(rng.randrange(0, 12)):
        r = llff.allocate(holes, rng.choice([16, 24, 32, 48]), 8)
        if r is None:
            break
        holes = r[2]
        live.append((r[0], r[1]))
        if rng.random() < 0.6:
            r2 = llff.allocate(holes, 16, 8)
            if r2 is None:
                break
            holes = r2[2]
            live.append((r2[0], r2[1]))
            holes = llff.deallocate(holes, BOT, TOP, r[0], r[1])
            live.remove((r[0], r[1]))
    tau = bcmodel.hi(holes, TOP)
    cap.setup(holes, live)
    fill(cap, addrs[0], [g.word() for _ in range(2 * nc)])
    fill(cap, addrs[1], [rng.getrandbits(64) for _ in range(nw)])
    return [addrs[0], nc, addrs[1], nw], tau


CASES = {'glued': case_glued, 'novel': case_novel, 'lanes': case_lanes, 'at': case_at, 'roots': case_roots, 'config': case_config, 'queries': case_queries,
         'foldrow': case_foldrow, 'duplex': case_duplex}


def main():
    a = sys.argv[1:]
    fn, N, seed = a[0], int(a[1]), int(a[2])
    elf = os.path.join(capture.ROOT, 'out/genF.elf')
    i = 3
    while i < len(a):
        if a[i] == '--mutate': MUT.add(a[i + 1]); i += 2
        elif a[i] == '--elf': elf = a[i + 1]; i += 2
        else: raise SystemExit('unknown option ' + a[i])
    con = next(c for c in list(whir.ALL) + list(whir2.CONTRACTS['whir2']) if c.name == FNS[fn])
    cap = FCap(elf, con)
    entry = next(addr for mod, addr, _ in capture.funcs() if mod == con.modules[0])
    rng = random.Random(seed)
    g = Gen(rng)
    stats, fails = collections.Counter(), []
    out = lambda s: print(s, flush=True)
    out('fuzz_whir.py %s' % ' '.join(sys.argv[1:]))
    out('%s at %x, %d cases, seed %d, mutations %s' % (con.name, entry, N, seed, ','.join(sorted(MUT)) or '-'))

    def fail(kind, msg, args):
        stats['FAIL ' + kind] += 1
        if len(fails) < 20:
            fails.append('%s: %s; args %s' % (kind, msg, ' '.join('%x' % v for v in args)))

    for _ in range(N):
        args, tau = CASES[fn](g, cap)
        x = [rng.getrandbits(64) for _ in range(32)]
        x[0], x[2] = 0, SP
        for k, v in enumerate(args):
            x[10 + k] = v
        cap.x = x
        before = dict((k, dict(v)) for k, v in cap.cres.items())
        # `tau` is the shadow's top at entry (`capture.Cap.enter`): any larger `tau` only weakens every check
        try:
            cap.run(entry, RET, 400_000_000)
            outcome = 'ret'
        except emu.Halt:
            outcome = 'halt'
            cap.stop_inflight('halt')
        except emu.Fault as e:
            fail('fault', str(e), args)
            continue
        r = cap.cres.get(con.name, {})
        b = before.get(con.name, {})
        d = {k: r.get(k, 0) - b.get(k, 0) for k in ('calls', 'pre_fail', 'fail', 'inflight')}
        if cap.badwin:
            fail('window', ', '.join(cap.badwin), args)
        if cap.errs:
            fail('shadow/abi', cap.errs[0], args)
        if d['pre_fail']:
            fail('pre', r['first'][-1] if r.get('first') else '?', args)
            continue
        if outcome == 'ret':
            cap.ret(RET)
            if cap.stack:
                fail('sp', 'the call returned with sp %x, entry %x' % (cap.x[2], SP), args)
                continue
            r = cap.cres.get(con.name, {})
            d = {k: r.get(k, 0) - b.get(k, 0) for k in ('calls', 'pre_fail', 'fail', 'inflight')}
            if d['pre_fail']:
                fail('pre', r['first'][-1] if r.get('first') else '?', args)
                continue
            if d['fail']:
                fail('post/frame/heap', r['first'][-1] if r.get('first') else '?', args)
                continue
            res = 'ret'
            if con.name in ('DeriveConfigC', 'SampleQueriesC'):
                res = 'ret Err' if cap.peek(args[0]) == M64 else 'ret Ok'
            stats[res] += 1
        else:
            c = cap.cframes[0].cons[0] if cap.cframes else None
            if c is not None and c.pre_fail is not None:
                fail('pre', c.pre_fail, args)
            elif d['inflight'] != 1:
                fail('stop', 'halted outside the call', args)
            elif d['fail']:
                fail('stop', r['first'][-1] if r.get('first') else '?', args)
            else:
                why = 'Model fails' if c is not None and getattr(c.con, 'fail_ok', lambda c: False)(c) else 'no Room'
                stats['halt 2 (%s)' % why] += 1
            # the halted call's frames stay on the stack: clear them for the next case
            cap.stack, cap.cframes = [], []
        if len(cap.cres.get(con.name, {}).get('first', [])) > 10:
            cap.cres[con.name]['first'] = cap.cres[con.name]['first'][-2:]
    for f in fails:
        out('  ' + f)
    nf = sum(v for k, v in stats.items() if k.startswith('FAIL'))
    out('summary: %s %d cases, %d failures; %s' % (con.name, N, nf, ', '.join(
        '%s %d' % kv for kv in sorted(stats.items()))))


if __name__ == '__main__':
    main()

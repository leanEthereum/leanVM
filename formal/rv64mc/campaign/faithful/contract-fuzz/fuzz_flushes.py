# Wave L2's fuzzer for the seven `Flushes` contracts (`ProofF/Layout/Flushes/Defs.lean`, `contracts/flushes.py`):
# the capture (`capture.py`'s checks: `Pre` at every call, the convention, ABI, frame, the post, the heap post, peak
# and drift, the stop, the value by the Model route) at every call of the seven, from `_start` on whole guest inputs,
# in one of five modes, plus the charge: every call's allocations (`alignSize`d, frees not credited) are summed and a
# returning call whose sum exceeds `P` fails. Standard library only.
#
#   python3 -I fuzz_flushes.py MODE SEED [capture.py options] WORDS...
#
# MODE: `capture` runs the inputs as they are (`tables` is a constant, so every input makes the same calls). The other
# modes pick one call per run (a module of the seven and an occurrence, at random), perturb it at its entry (written
# untracked, before the frame and `Pre`) and end the run when it returns: `heap` carves the heap's last hole into one
# to eight blocks in use separated by holes, and on half the runs moves the `Flushes` header (copied) or the result's
# slot into one of those blocks; `stack` writes random words over the stack the call may use, random values into
# every register that is not an argument (nor `ra`, `sp`, `gp`, `tp`), and for closure 3 random payloads under every
# `None` tag (`e`, `o` and `missing`: review m3); `full` leaves a hole of `16..P + 64` bytes at the top of the heap,
# `P` the targeted call's peak (the allocator's stop fires on about half the runs); `shape` varies the arguments within the Pre: `counted`'s suffix length, the
# counts and opcodes, `memory_cols`' column count (one: the `constant(ZERO)` branch), `bytecode`'s operand count
# (truncated), closure 3's options and lanes, `flushes_arith`'s opcode and `multiply`; `place` moves the written
# region on or next to an argument region where `Pre` allows it (`place`, review m2). The perturbed call's outer
# calls are not checked in those runs (the perturbation changed the heap under them); mode `capture` checks them.
import sys, os, random, zlib, bisect
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import capture, emu, bcmodel
from llff import align_size
from contracts import flushes as fl
from contracts.common import TOP, STACKTOP

MODE, SEED = sys.argv[1], int(sys.argv[2])
assert MODE in ('capture', 'heap', 'stack', 'full', 'shape', 'place'), MODE
del sys.argv[1:3]
capture.MUTATIONS.update(fl.MUTATIONS)
ARGS = {c.modules[0]: (c, n) for c, n in zip(fl.ALL, (3, 6, 4, 4, 5, 6, 3))}  # each module's argument registers
COUNT = {'Verifier.Layout.Flushes.StateDerived': 4, 'Verifier.Layout.Flushes.Counted': 37,
         'Verifier.Layout.Flushes.Bytecode': 4, 'Verifier.Layout.Flushes.Memory': 7,
         'Verifier.Layout.Flushes.MemoryCols': 6, 'Verifier.Layout.FlushesKeccak.Closure3': 52,
         'Verifier.Layout.FlushesArith': 2}
RNG = [random.Random(SEED)]
TARGET = [None]
_run_one, _enter, _ret, _on_alloc = capture.run_one, capture.Cap.enter, capture.Cap.ret, capture.Cap.on_alloc


def run_one(args):
    r = RNG[0] = random.Random('%d/%s/%d' % (SEED, args[0], zlib.crc32(repr(args[1][:64]).encode())))
    m = r.choice(sorted(COUNT))
    TARGET[:] = [[m, r.randrange(COUNT[m])]]
    CHARGE.clear()
    PLACED[0] = ''
    return _run_one(args)


# `fuzz_tables.py`'s carving (that module patches the capture when imported, so it is copied here)
def last_hole_prev(cap):
    """The hole list's node before the last hole, or None when the last hole does not end at the top."""
    h0, hs = cap.holes[-1]
    if h0 + hs != TOP:
        return None
    prev = cap.selfp
    while cap.peek(prev + 8) != h0:
        prev = cap.peek(prev + 8)
        if prev == 0:
            return None
    return prev


def use(cap, a, size):
    """Mark `[a, a + size)` in use in the shadow heap and in the allocator's `used`."""
    q = cap.seq
    cap.seq += 1
    cap.live[a] = (size, q)
    cap.order[q] = a
    bisect.insort(cap.starts, a)
    cap.used += size
    cap.store(cap.alloc, 8, cap.peek(cap.alloc) + size, track=False)


def carve(cap, pieces, slack=1 << 20):
    """Replace the last hole `[h0, TOP)` by blocks in use and holes, `pieces` a list of `(kind, size)` from `h0`
    (kinds `use`, `hole`), the rest a final hole to the top of at least `slack` bytes; memory, the allocator's `used`
    and the shadow alike."""
    prev = last_hole_prev(cap)
    if prev is None:
        return []
    h0, hs = cap.holes[-1]
    if sum(s for _, s in pieces) + max(slack, 16) > hs:
        return []
    a, holes, blocks = h0, [], []
    for kind, s in pieces:
        (holes if kind == 'hole' else blocks).append((a, s))
        a += s
    holes.append((a, TOP - a))
    for k, (p, s) in enumerate(holes):
        cap.store(p, 8, s, track=False)
        cap.store(p + 8, 8, holes[k + 1][0] if k + 1 < len(holes) else 0, track=False)
    cap.store(prev + 8, 8, holes[0][0], track=False)
    for p, s in blocks:
        use(cap, p, s)
    cap.holes = cap.holes[:-1] + holes
    cap.hi = bcmodel.hi(cap.holes, TOP)
    return blocks


def heap(cap, mod):
    r, x = RNG[0], cap.x
    pieces = []
    for _ in range(r.randrange(1, 9)):
        pieces.append(('use', 16 * r.randrange(1, 1025)))
        pieces.append(('hole', 16 * r.randrange(1, 257)))
    blocks = carve(cap, pieces[:-1])  # no hole beside the final one: the hole list stays canonical
    n = 24 if mod.endswith('Closure3') else 48
    if blocks and r.random() < 0.5:
        p, s = r.choice(blocks)
        if s >= n:
            a = p + 8 * r.randrange(0, (s - n) // 8 + 1)
            if not mod.endswith(('Closure3', 'FlushesArith')):
                for k in range(0, 48, 8):
                    cap.store(a + k, 8, cap.peek(x[10] + k), track=False)
            x[10] = a


def stack(cap, mod):
    r, x = RNG[0], cap.x
    need = capture.needs()[mod]
    for a in range((x[2] - need) & ~7, x[2], 8):
        cap.store(a, 8, r.getrandbits(64), track=False)
    nargs = ARGS[mod][1]
    for k in list(range(5, 10)) + list(range(10 + nargs, 32)):
        x[k] = r.getrandbits(64)
    if mod.endswith(('Closure3', 'FlushesArith')):
        for k in range(0, 24 if mod.endswith('Closure3') else 48, 8):
            cap.store(x[10] + k, 8, r.getrandbits(64), track=False)
    if mod.endswith('Closure3'):
        for t, v in ((12, 13), (14, 15)):
            if x[t] == 0:
                x[v] = r.getrandbits(64)
        pm = cap.peek(x[11] + 16)
        if cap.peek(pm) == 0:
            cap.store(pm + 8, 8, r.getrandbits(64), track=False)


def target_p(cap, mod):
    """The targeted call's `P`, from its contract on the state at its entry (None if `Pre` fails there)."""
    con = ARGS[mod][0]
    f = capture.Frame()
    f.regs, f.sp, f.tau = list(cap.x), cap.x[2], cap.hi
    c = capture.Call(cap, f, con)
    if con.pre(c) is not None:
        return None
    c.data = con.snap(c)
    return con.P(c)


def full(cap, mod):
    """A hole of `16..P + 64` bytes left at the top of the heap, `P` the targeted call's peak, on half the runs at
    most 128 bytes (review m3: a gap up to 16 KiB never made closure 3 stop; its `P`, at most 376, is well above
    what most of its calls allocate)."""
    r = RNG[0]
    h0, hs = cap.holes[-1]
    P = target_p(cap, mod)
    hi = ((1 << 14) if P is None else P + 64) // 16 + 1
    gap = 16 * r.randrange(1, (min(hi, 8) if r.random() < 0.5 else hi) + 1)  # half the runs: at most 128 bytes
    if hs - gap >= 16:
        carve(cap, [('use', hs - gap)], 0)


def shape(cap, mod):
    r, x = RNG[0], cap.x
    big = lambda: r.choice([r.randrange(64), r.getrandbits(64)])
    if mod.endswith('Counted'):
        x[15] = r.randrange(x[15] + 1)
        x[13] = big()
    elif mod.endswith('Bytecode'):
        x[11], x[12] = big(), big()
        n = cap.peek(x[13] + 16)
        cap.store(x[13] + 16, 8, r.randrange(n + 1), track=False)
    elif mod.endswith('MemoryCols'):
        x[12] = big()
        if r.random() < 0.5:
            x[14] = 1
    elif mod.endswith('Memory'):
        x[12] = big()
    elif mod.endswith('Closure3'):
        lanes = cap.peek(cap.peek(cap.peek(x[11])))
        for t, v in ((12, 13), (14, 15)):
            if r.random() < 0.5:
                x[t], x[v] = 0, r.getrandbits(64)
            else:
                x[t], x[v] = 1, r.randrange(min(1 << 64, (1 << 64) - lanes))
                if r.random() < 0.3 and t == 14 and x[12] == 1:
                    x[v] = x[13]  # the lanes equal: `col(a, 0)`'s tail call
    elif mod.endswith('FlushesArith'):
        x[11], x[12] = big(), r.choice([0, 1, r.getrandbits(64)])


PLACED = ['']


def pre_holds(cap, mod):
    """The targeted call's `Pre` on the state at its entry."""
    con = ARGS[mod][0]
    f = capture.Frame()
    f.regs, f.sp, f.tau = list(cap.x), cap.x[2], cap.hi
    return con.pre(capture.Call(cap, f, con)) is None


def place(cap, mod):
    """Rule 16's adversarial placement (review m2): the written region (the `Flushes` header at `a0`, 48 bytes; for
    closure 3 and `flushes_arith` the result's slot, 24 or 48 bytes) moved on, or next to, an argument region (each
    argument register pointing into the stack above `sp` or into a block in use, taken as 24 bytes there), at an
    8-aligned offset within 48 bytes of it, where `Pre` still holds; the `Flushes` header is copied there first, so
    on an overlap the argument's words are the header's. Candidates are tried in random order, overlaps first; a
    placement whose `Pre` fails is undone. The target's site line names the outcome (`placed on`, `placed next`
    with the offset from the region, or `placed none`)."""
    r, x = RNG[0], cap.x
    n = 24 if mod.endswith('Closure3') else 48
    copy = not mod.endswith(('Closure3', 'FlushesArith'))
    live = sorted(cap.live.items())
    inmem = lambda a, k: (x[2] <= a and a + k <= STACKTOP) or any(p <= a and a + k <= p + z for p, (z, _) in live)
    regs = [x[10 + k] for k in range(1, ARGS[mod][1]) if x[10 + k] % 8 == 0 and inmem(x[10 + k], 8)]
    cands = []
    for v in regs:
        for d in range(-48, 49, 8):
            a = (v + d) & ((1 << 64) - 1)
            if a != x[10] and inmem(a, n):
                cands.append((0 if a < v + 24 and v < a + n else 1, r.random(), a))
    old, saved = x[10], {}
    for kind, _, a in sorted(cands):
        saved = {k: cap.peek(a + k) for k in range(0, n, 8)}
        if copy:
            hdr = [cap.peek(old + k) for k in range(0, 48, 8)]
            for k in range(0, 48, 8):
                cap.store(a + k, 8, hdr[k // 8], track=False)
        x[10] = a
        if pre_holds(cap, mod):
            PLACED[0] = ' placed %s a0 %x' % ('on' if kind == 0 else 'next', a)
            return
        x[10] = old
        for k, w in saved.items():
            cap.store(a + k, 8, w, track=False)
    PLACED[0] = ' placed none'


def enter(self, fi):
    mod = self.mods[fi]
    fire = False
    if MODE != 'capture' and mod in COUNT and not (self.stack and self.stack[-1].fi == fi):
        t = TARGET[0]
        if t[0] == mod:
            if t[1] == 0:
                {'heap': heap, 'stack': stack, 'full': full, 'shape': shape, 'place': place}[MODE](self, mod)
                fire = True
                for g in self.stack:  # the perturbation changed the heap under the outer calls: they are not checked
                    if g.cons:
                        g.cons = []
            t[1] -= 1
    n = len(self.stack)
    _enter(self, fi)
    if mod in COUNT and len(self.stack) > n:  # `Frame` has slots: the charge and the target are kept by frame id
        f = self.stack[-1]
        CHARGE[id(f)] = 0
        if fire:
            TARGET.append(id(f))


CHARGE = {}


def on_alloc(self, f):
    _on_alloc(self, f)
    for g in self.stack:
        if id(g) in CHARGE:
            CHARGE[id(g)] += align_size(f.aux[2])


def ret(self, pc):
    st = self.stack
    done = MODE != 'capture' and any(id(g) in TARGET[1:] and g.ra == pc and g.sp == self.x[2] for g in st)
    _ret(self, pc)
    if done:
        raise emu.Halt('end of the perturbed call')


def charged(base):
    class Site(base):
        def post(self, c, r):
            e = super().post(c, r)
            ch = CHARGE.get(id(c.f), 0)
            if e is None and ch > self.P(c):
                e = 'charge %d above P %d' % (ch, self.P(c))
            return e

        def site(self, c):
            net = sum(z for _, z in c.cap.new_live(c.f)) if c.f.nalloc else 0
            return '%s%s | %s | allocated %d peak %d P %s net %d' % (
                MODE, (' target' + PLACED[0]) if id(c.f) in TARGET[1:] else '', super().site(c), CHARGE.get(id(c.f), 0),
                c.f.peak - c.f.tau, self.P(c) if c.data else '-', net)
    Site.__name__ = base.__name__
    return Site()


capture.CONTRACTS['flushes'] = [charged(type(c)) for c in fl.ALL]
capture.run_one, capture.Cap.enter, capture.Cap.ret, capture.Cap.on_alloc = run_one, enter, ret, on_alloc

if __name__ == '__main__':
    print('fuzz_flushes.py mode %s seed %d' % (MODE, SEED), flush=True)
    sys.exit(capture.main())

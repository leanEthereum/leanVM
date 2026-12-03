# Wave L3's fuzzer for `TablesC` (`ProofF/Shared/Contracts/Layout.lean`, `contracts/tables.py`): the capture
# (`capture.py`'s checks: `Pre` at every call, the convention, ABI, frame, the post, the heap post, peak and drift,
# the stop, the value by the Model route) at every `tables` call, from `_start` on whole guest inputs, in one of four
# modes. `tables` takes no argument but its slot, so the perturbed modes vary what lies around it. Standard library
# only.
#
#   python3 -I fuzz_tables.py MODE SEED [capture.py options] WORDS...
#
# MODE: `capture` runs the inputs as they are. The other modes perturb each call at its entry (written untracked,
# before the frame and `Pre`), then end the run when the call returns: `heap` carves the heap's last hole into one to
# eight blocks in use (16 bytes to 16 KiB each) separated by holes of 16 bytes to 4 KiB, so that the call's first
# fits land in the holes and its blocks sit among others', and on half the calls (at random) moves the slot into one
# of those blocks (8-aligned, at a random offset); `stack` writes random words over the stack the call may use
# (`need` bytes below its `sp`) and over the slot, and random values into every register but `ra`, `sp`, `gp`, `tp`
# and `zero`; `full` leaves a hole of `16..2^19` bytes at the top of the heap with a block in use below it (no `Room`
# at the peak below about `tablesP`, so the allocator's stop may fire). Each call's site line names its mode, the
# bytes the call allocated (`alignSize`-charged, frees not credited), its peak above `tau` and the bytes it leaves
# live.
import sys, os, random, zlib, bisect
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import capture, emu, bcmodel
from llff import align_size
from contracts import tables as tb
from contracts.common import TOP

MODE, SEED = sys.argv[1], int(sys.argv[2])
assert MODE in ('capture', 'heap', 'stack', 'full'), MODE
del sys.argv[1:3]
capture.MUTATIONS.update(tb.MUTATIONS)
MOD = 'Verifier.Layout.Tables'
RNG = [random.Random(SEED)]
_run_one, _enter, _ret, _on_alloc = capture.run_one, capture.Cap.enter, capture.Cap.ret, capture.Cap.on_alloc


def run_one(args):
    RNG[0] = random.Random('%d/%s/%d' % (SEED, args[0], zlib.crc32(repr(args[1][:64]).encode())))
    return _run_one(args)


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


def heap(cap):
    r = RNG[0]
    pieces = []
    for _ in range(r.randrange(1, 9)):
        pieces.append(('use', 16 * r.randrange(1, 1025)))
        pieces.append(('hole', 16 * r.randrange(1, 257)))
    blocks = carve(cap, pieces)
    if blocks and r.random() < 0.5:
        p, s = r.choice(blocks)
        if s >= 24:
            cap.x[10] = p + 8 * r.randrange(0, (s - 24) // 8 + 1)


def stack(cap):
    r, x = RNG[0], cap.x
    need = capture.needs()[MOD]
    for a in range((x[2] - need) & ~7, x[2], 8):
        cap.store(a, 8, r.getrandbits(64), track=False)
    for k in range(3):
        cap.store(x[10] + 8 * k, 8, r.getrandbits(64), track=False)
    for k in list(range(5, 10)) + list(range(11, 32)):
        x[k] = r.getrandbits(64)


def full(cap):
    r = RNG[0]
    h0, hs = cap.holes[-1]
    gap = 16 * r.randrange(1, 1 << 15)
    if hs - gap >= 16:
        carve(cap, [('use', hs - gap)], 0)


def enter(self, fi):
    if self.mods[fi] == MOD and not (self.stack and self.stack[-1].fi == fi):
        {'heap': heap, 'stack': stack, 'full': full}.get(MODE, lambda c: None)(self)
        self.tbsum = 0
    _enter(self, fi)


def on_alloc(self, f):
    _on_alloc(self, f)
    if any(self.mods[g.fi] == MOD for g in self.stack):
        self.tbsum = getattr(self, 'tbsum', 0) + align_size(f.aux[2])


def ret(self, pc):
    st = self.stack
    done = MODE != 'capture' and any(self.mods[g.fi] == MOD and g.ra == pc and g.sp == self.x[2] for g in st)
    _ret(self, pc)
    if done:
        raise emu.Halt('end of the perturbed call')


class Site(tb.TablesC):
    def post(self, c, r):
        # The proof bounds the call's charge (every allocation `alignSize`d, frees not credited) by `P`, not only
        # its peak: a returning call whose charge exceeds `P` fails (mutation `tb-P-charge`).
        e = super().post(c, r)
        if e is None and getattr(c.cap, 'tbsum', 0) > self.P(c):
            e = 'charge %d above P %d' % (c.cap.tbsum, self.P(c))
        return e

    def site(self, c):
        net = sum(z for _, z in c.cap.new_live(c.f)) if c.f.nalloc else 0
        return '%s | %s | allocated %d peak %d net %d' % (MODE, super().site(c), getattr(c.cap, 'tbsum', 0),
                                                         c.f.peak - c.f.tau, net)


capture.CONTRACTS['tables'] = [Site()]
capture.run_one, capture.Cap.enter, capture.Cap.ret, capture.Cap.on_alloc = run_one, enter, ret, on_alloc

if __name__ == '__main__':
    print('fuzz_tables.py mode %s seed %d' % (MODE, SEED), flush=True)
    sys.exit(capture.main())

# Wave L1b's fuzzer for `BuildLayoutC` (`ProofF/Shared/Contracts/Layout.lean`, `contracts/build_layout.py`): the
# capture (`capture.py`'s checks: `Pre` at every call, the convention, ABI, frame, the post, the heap post, peak and
# drift, the stop, the value by the Model route) at every `build_layout` call, from `_start` on whole guest inputs,
# in one of four modes. Standard library only.
#
#   python3 -I fuzz_build_layout.py MODE SEED [capture.py options] WORDS...
#
# MODE: `capture` runs the inputs as they are. The other modes perturb each call at its entry (registers and the
# words `build_layout` reads, written untracked, before the frame and `Pre`), then end the run when the call
# returns (`build_layout` is checked; what `walk` does after a perturbed layout is not): `err` makes the Model fail
# (`log_memory` out of `1..=30`, a row above `2^30`, a length not a power of two or out of `2^4..=2^34`), `ok`
# draws arguments the Model accepts (`log_memory` in `1..=30`, rows in `0..=2^30` with the bounds weighted, a length
# `2^k`, `k` in `4..=34`), `full` leaves a hole of `16..2^18` bytes at the top of the heap with a block in use below
# it (no `Room` at the peak, so the allocator's stop may fire). Each call's site line names its mode, the number of
# bytes the call allocated (`alignSize`-charged, frees not credited) and its peak above `tau`.
import sys, os, random, zlib
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import capture, emu, bcmodel
from llff import align_size
from contracts import build_layout as bl
from contracts.common import TOP, MUT

MODE, SEED = sys.argv[1], int(sys.argv[2])
assert MODE in ('capture', 'err', 'ok', 'full'), MODE
del sys.argv[1:3]
capture.CONTRACTS['build_layout'] = [bl.BuildLayoutC()]
capture.MUTATIONS.update(bl.MUTATIONS)
MOD = 'Verifier.Layout.BuildLayout'
RNG = [random.Random(SEED)]
_run_one, _enter, _ret, _on_alloc = capture.run_one, capture.Cap.enter, capture.Cap.ret, capture.Cap.on_alloc


def run_one(args):
    RNG[0] = random.Random('%d/%s/%d' % (SEED, args[0], zlib.crc32(repr(args[1][:64]).encode())))
    return _run_one(args)


def pick_row(r):
    return r.choice([0, 1, 2, 1 << 30, (1 << 30) - 1, r.randrange(1 << 30), r.randrange(1 << 16), r.randrange(64)])


def perturb(cap):
    """Rewrite `a2`, the rows and the bytecode's length for mode `err` or `ok` (untracked stores)."""
    r, x = RNG[0], cap.x
    rows = [cap.peek(x[13] + 8 * k) for k in range(x[14])]
    n = cap.peek(x[11] + 24)
    lm = x[12]
    if MODE == 'ok':
        lm = r.choice([1, 30, r.randrange(1, 31)])
        rows = [pick_row(r) for _ in rows]
        n = 1 << r.choice([4, 34, r.randrange(4, 35)])
    else:
        which = r.choice(['lm', 'rows', 'len', 'all'])
        if which in ('lm', 'all'):
            lm = r.choice([0, 31, 1 << 63, (1 << 64) - 1, r.randrange(31, 1 << 64)])
        if which in ('rows', 'all') and rows:
            rows[r.randrange(len(rows))] = r.choice([(1 << 30) + 1, (1 << 64) - 1, r.randrange((1 << 30) + 1, 1 << 64)])
        if which in ('len', 'all'):
            n = r.choice([0, 3, 1 << 3, 1 << 35, 1 << 63, r.randrange(1 << 40) | 3, (1 << 20) + 1])
    x[12] = lm
    for k, v in enumerate(rows):
        cap.store(x[13] + 8 * k, 8, v, track=False)
    cap.store(x[11] + 24, 8, n, track=False)


def fill(cap):
    """Mode `full`: a block in use from the last hole's start to `TOP - gap`, the hole `[TOP - gap, TOP)` (memory,
    the allocator's `used`, and the shadow heap alike)."""
    r = RNG[0]
    h0, hs = cap.holes[-1]
    gap = 16 * r.randrange(1, 1 << 14)
    if h0 + hs != TOP or hs - gap < 16:
        return
    prev = cap.selfp
    while cap.peek(prev + 8) != h0:
        prev = cap.peek(prev + 8)
        if prev == 0:
            return
    a = TOP - gap
    cap.store(prev + 8, 8, a, track=False)
    cap.store(a, 8, gap, track=False)
    cap.store(a + 8, 8, 0, track=False)
    size = a - h0
    cap.store(cap.alloc, 8, cap.peek(cap.alloc) + size, track=False)
    cap.holes = cap.holes[:-1] + [(a, gap)]
    q = cap.seq
    cap.seq += 1
    cap.live[h0] = (size, q)
    cap.order[q] = h0
    import bisect
    bisect.insort(cap.starts, h0)
    cap.used += size
    cap.hi = bcmodel.hi(cap.holes, TOP)


def enter(self, fi):
    if self.mods[fi] == MOD and not (self.stack and self.stack[-1].fi == fi):
        if MODE in ('err', 'ok'):
            perturb(self)
        elif MODE == 'full':
            fill(self)
        self.blsum = 0
    _enter(self, fi)


def on_alloc(self, f):
    _on_alloc(self, f)
    if any(self.mods[g.fi] == MOD for g in self.stack):
        self.blsum = getattr(self, 'blsum', 0) + align_size(f.aux[2])


def ret(self, pc):
    st = self.stack
    done = MODE != 'capture' and any(self.mods[g.fi] == MOD and g.ra == pc and g.sp == self.x[2] for g in st)
    _ret(self, pc)
    if done:
        raise emu.Halt('end of the perturbed call')


class Site(bl.BuildLayoutC):
    def site(self, c):
        return '%s | %s | allocated %d peak %d' % (MODE, super().site(c), getattr(c.cap, 'blsum', 0),
                                                   c.f.peak - c.f.tau)


capture.CONTRACTS['build_layout'] = [Site()]
capture.run_one, capture.Cap.enter, capture.Cap.ret, capture.Cap.on_alloc = run_one, enter, ret, on_alloc

if __name__ == '__main__':
    print('fuzz_build_layout.py mode %s seed %d' % (MODE, SEED), flush=True)
    sys.exit(capture.main())

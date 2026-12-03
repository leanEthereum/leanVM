# Wave L1b's fuzzer for `BuildLayoutC` (`ProofF/Shared/Contracts/Layout.lean`, `contracts/build_layout.py`): the
# capture (`capture.py`'s checks: `Pre` at every call, the convention, ABI, frame, the post, the heap post, peak and
# drift, the stop, the value by the Model route) at every `build_layout` call, from `_start` on whole guest inputs,
# in one of five modes. Standard library only.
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
#
# Mode `errpast` (review A-1): the arguments as in `ok`, then at `0x800267b0` (`ld a0, 0(s3)`, the placements' first
# read of the offsets `s3`, `s6 = kappas.len`, past every guard and every allocation but the placements') the tag of
# one offset is cleared (untracked): `offsets[0]` (exit `0x800267b8 -> 0x80026804`), or a random later column with a
# block of its own (column `k <= 65` or `k >= 131`, exit `0x80026a04 -> 0x80026ac4`, which frees the partial
# placements), or, at the first visit of `0x80026a38` (a q_keccak slot, after column 4 has been read),
# `offsets[QKECCAK = 4]` (exit `0x80026a3c -> 0x80026ac4`). At return the capture checks the tag, word 1 `= 0x1c`
# (`contracts/build_layout.py`'s `post`, `c.inj`), the shadow heap (nothing returned, nothing in use at entry
# freed: `live' = live`), the frame, the saves and the stop. The state is off the Model (the Model has every offset),
# so this mode skips the Model route. The site line names the target and the exits taken (the branch at
# `0x800267b8`, `0x80026a04`, `0x80026a3c`, the dead niche test at `0x80026abc`, and the common tail `0x80026810`).
# The mutations `bl-saves` and `bl-sret` use the same hook; `bl-frame-caller` writes at the entry.
import sys, os, random, zlib
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import capture, emu, bcmodel
from contracts.common import STACKLIM
from llff import align_size
from contracts import build_layout as bl
from contracts.common import TOP, MUT

MODE, SEED = sys.argv[1], int(sys.argv[2])
assert MODE in ('capture', 'err', 'ok', 'full', 'errpast'), MODE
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
    if MODE in ('ok', 'errpast'):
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
        if MODE in ('err', 'ok', 'errpast'):
            perturb(self)
        elif MODE == 'full':
            fill(self)
        self.blsum = 0
    _enter(self, fi)
    c = bl_call(self)
    if c is not None and 'bl-frame-caller' in MUT and c.pre_fail is None:
        a = c.regs[10] + bl.LAYOUT
        self.store(a, 8, self.peek(a))


def bl_call(cap):
    """The `build_layout` call on top of the stack, or None."""
    st = cap.stack
    if st and cap.mods[st[-1].fi] == MOD and st[-1].cons:
        return st[-1].cons[0]
    return None


def own_columns(n):
    """The columns below `n` read through `offsets[column]` (`0x800269fc`): `k <= 65` or `k >= 131`."""
    return [k for k in range(1, n) if k <= 65 or k >= 131]


def at_offsets(cap):
    """`0x800267b0`: mode `errpast` picks a target and clears its tag; mutations `bl-saves`, `bl-sret`."""
    c = bl_call(cap)
    if c is None:
        return
    x, r = cap.x, RNG[0]
    s3, s6, sp = x[19], x[22], x[2]
    if MODE == 'errpast':
        own = own_columns(s6)
        c.target = r.choice(['first', 'own', 'qkeccak'] if own else ['first', 'qkeccak'])
        if c.target != 'qkeccak':
            k = 0 if c.target == 'first' else r.choice(own)
            cap.store(s3 + 16 * k, 8, 0, track=False)
            c.inj = (c.target, k)
    if 'bl-saves' in MUT:
        cap.store(sp + 0x228, 8, cap.peek(sp + 0x228) ^ 1, track=False)
    if 'bl-sret' in MUT:
        cap.store(sp + 0x18, 8, cap.peek(sp + 0x18) + 8, track=False)


def at_qkeccak(cap):
    """`0x80026a38` (`ld a3, 0x40(s3)`): target `qkeccak` clears `offsets[4]`'s tag at the first visit."""
    c = bl_call(cap)
    if c is not None and getattr(c, 'target', None) == 'qkeccak' and getattr(c, 'inj', None) is None:
        cap.store(cap.x[19] + 0x40, 8, 0, track=False)
        c.inj = ('qkeccak', 4)


def exit_probe(name, taken):
    def h(cap):
        c = bl_call(cap)
        if c is not None and taken(cap.x):
            c.exits = getattr(c, 'exits', []) + [name]
    return h


HOOKS = {0x800267b0: at_offsets, 0x80026a38: at_qkeccak,
         0x800267b8: exit_probe('7b8->804', lambda x: x[10] == 0),
         0x80026a04: exit_probe('a04->ac4', lambda x: x[12] == 0),
         0x80026a3c: exit_probe('a3c->ac4', lambda x: x[13] == 0),
         0x80026abc: exit_probe('abc->810', lambda x: x[9] == x[11]),
         0x80026810: exit_probe('tail 810', lambda x: True)}
_init = capture.Cap.__init__


def init(self, *a, **k):
    _init(self, *a, **k)
    for pc, fn in HOOKS.items():
        old = self.hooks.get(pc)

        def h(e, old=old, fn=fn):
            if old is not None:
                old(e)
            fn(self)
        self.hooks[pc] = h


_may_write = capture.Cap.may_write


def may_write(self, f, c, a, b):
    """Mutation `bl-frame-below`: `build_layout`'s write set without its stack below the entry `sp`."""
    if 'bl-frame-below' in MUT and c.con.name == bl.BuildLayoutC.name and STACKLIM <= a < f.sp:
        return c.con.out(c, a)
    return _may_write(self, f, c, a, b)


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
    if MODE == 'errpast':
        model_src = None  # off the Model: no Model route in this mode

    def site(self, c):
        s = '%s | %s | allocated %d peak %d' % (MODE, super().site(c), getattr(c.cap, 'blsum', 0), c.f.peak - c.f.tau)
        if MODE == 'errpast':
            s += ' | target %s%s | exits %s' % (getattr(c, 'target', '-'), '' if getattr(c, 'inj', None) else
                                                ' (not cleared)', ' '.join(getattr(c, 'exits', [])) or 'none')
        return s


capture.CONTRACTS['build_layout'] = [Site()]
capture.run_one, capture.Cap.enter, capture.Cap.ret, capture.Cap.on_alloc = run_one, enter, ret, on_alloc
capture.Cap.__init__, capture.Cap.may_write = init, may_write

if __name__ == '__main__':
    print('fuzz_build_layout.py mode %s seed %d' % (MODE, SEED), flush=True)
    if MODE == 'errpast':
        print('mode errpast: an offset\'s tag cleared at 0x800267b0 or 0x80026a38; the state is off the Model, so '
              'the Model route is skipped', flush=True)
    sys.exit(capture.main())

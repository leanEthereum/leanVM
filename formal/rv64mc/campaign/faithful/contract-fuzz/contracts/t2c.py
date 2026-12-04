# Track T's `Vec` runtime contracts (`ProofF/Shared/Contracts/Runtime.lean`): `ConcatVecEC`, `ConcatSliceEC`,
# `FromElemOptEC`, each `alloc` with one new buffer (none for no bytes), peak and drift its `alignSize`, the stop
# exact (no `Room`); each `concat`'s result has capacity its length. Mutations: `concat-swap` (the reference
# `ys ++ xs`), `fromelem-n1` (one copy short), `runtime-P-zero` (peak and drift 0), `concatvec-cap-plus1` and
# `concatslice-cap-plus1` (that `concat`'s capacity pin wants the length plus one).
from contracts.common import Contract, read_ok, dst_ok, apart, stop_exact, in_window, off_free, STACKLIM, MUT
from llff import align_size


def alloc_p(nbytes):
    return 0 if nbytes == 0 or 'runtime-P-zero' in MUT else align_size(nbytes)


def live_sizes(c):
    return {b: s for b, (s, _) in c.cap.live.items()}


def sret_ok(c):
    res = c.regs[10]
    if res % 8 or not dst_ok(c.sp, res, 24):
        return 'DstOk sret'
    return None if off_free(live_sizes(c), res, 24) else 'sret in a free hole'


def evec(e, a):
    cap, ptr, ln = e.peek(a), e.peek(a + 8), e.peek(a + 16)
    return cap, ptr, [(e.peek(ptr + 16 * k), e.peek(ptr + 16 * k + 8)) for k in range(min(ln, 1 << 20))]


class Base(Contract):
    stops = True
    shape = 'alloc'

    def stop(self, c, x, mem):
        return stop_exact(c, x, self.P(c), False)

    def D(self, c):
        return self.P(c)

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 24

    def bufs(self, c, r):
        e, res = c.emu, c.regs[10]
        return [] if e.peek(res) == 0 else [(e.peek(res + 8), align_size(self.size * e.peek(res)))]

    def check_vec(self, c, want):
        cap, ptr, got = evec(c.emu, c.regs[10])
        if len(got) != len(want) or cap != len(got) + (1 if self.cap_mut in MUT else 0):
            return 'header: cap %d len %d, want len %d' % (cap, len(got), len(want))
        return None if got == want else 'elements differ'


class ConcatVecEC(Base):
    name = 'ConcatVecEC'
    modules = ('Alloc.Slice.SliceVecE.AsConcatE.Concat',)
    size = 16
    cap_mut = 'concatvec-cap-plus1'

    def pre(self, c):
        r = sret_ok(c)
        if r:
            return r
        a = c.regs[11]
        if a % 8:
            return 'a1 unaligned'
        if not read_ok(c.sp, a, 48) or not apart(c.regs[10], 24, a, 48) or not off_free(live_sizes(c), a, 48):
            return 'headers'
        if 16 * (c.emu.peek(a + 16) + c.emu.peek(a + 40)) > (1 << 63) - 1:
            return 'too long'
        return None

    def snap(self, c):
        return evec(c.emu, c.regs[11])[2], evec(c.emu, c.regs[11] + 24)[2]

    def P(self, c):
        a = c.regs[11]
        return alloc_p(16 * (c.emu.peek(a + 16) + c.emu.peek(a + 40)))

    def post(self, c, r):
        xs, ys = c.data
        return self.check_vec(c, ys + xs if 'concat-swap' in MUT else xs + ys)


class ConcatSliceEC(Base):
    name = 'ConcatSliceEC'
    modules = ('Alloc.Slice.SliceRefSliceE.AsConcatE.Concat',)
    size = 16
    cap_mut = 'concatslice-cap-plus1'

    def slices(self, c):
        e, a, n = c.emu, c.regs[11], c.regs[12]
        return [(e.peek(a + 16 * k), e.peek(a + 16 * k + 8)) for k in range(min(n, 1 << 16))]

    def pre(self, c):
        r = sret_ok(c)
        if r:
            return r
        a, n = c.regs[11], c.regs[12]
        if n == 0 or a % 8:
            return 'ss empty or a1 unaligned'
        if not read_ok(c.sp, a, 16 * n) or not apart(c.regs[10], 24, a, 16 * n) or \
                not off_free(live_sizes(c), a, 16 * n):
            return 'slices'
        for p, ln in self.slices(c):
            if ln == 0:
                continue
            # `ESliceH`'s nonempty case: 8-aligned, in a window, off the callee's stack; apart from `sret`
            if p % 8 or not in_window(p, 16 * ln) or not (p + 16 * ln <= STACKLIM or c.sp <= p):
                return 'ESliceH'
            if not apart(p, 16 * ln, c.regs[10], 24) or not off_free(live_sizes(c), p, 16 * ln):
                return 'a slice overlaps sret or lies in a free hole'
        if 16 * sum(ln for _, ln in self.slices(c)) > (1 << 63) - 1:
            return 'too long'
        return None

    def snap(self, c):
        e = c.emu
        return [[(e.peek(p + 16 * k), e.peek(p + 16 * k + 8)) for k in range(ln)] for p, ln in self.slices(c)]

    def P(self, c):
        return alloc_p(16 * sum(ln for _, ln in self.slices(c)))

    def post(self, c, r):
        ss = c.data
        if 'concat-swap' in MUT:
            ss = ss[::-1]
        return self.check_vec(c, [x for s in ss for x in s])

    def site(self, c):
        return 'count %d' % c.regs[12]


class FromElemOptEC(Base):
    name = 'FromElemOptEC'
    modules = ('Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal',)
    size = 24

    def pre(self, c):
        r = sret_ok(c)
        if r:
            return r
        a = c.regs[11]
        if a % 8:
            return 'a1 unaligned'
        if not read_ok(c.sp, a, 24) or not apart(c.regs[10], 24, a, 24) or not off_free(live_sizes(c), a, 24):
            return 'element'
        return None if 24 * c.regs[12] <= (1 << 63) - 1 else 'too many'

    def snap(self, c):
        e, a = c.emu, c.regs[11]
        return None if e.peek(a) == 0 else (e.peek(a + 8), e.peek(a + 16))

    def P(self, c):
        return alloc_p(24 * c.regs[12])

    def post(self, c, r):
        e, res, n = c.emu, c.regs[10], c.regs[12]
        o = c.data
        cap, ptr, ln = e.peek(res), e.peek(res + 8), e.peek(res + 16)
        want = n - 1 if 'fromelem-n1' in MUT and n else n
        if ln != want or cap < ln:
            return 'header'
        for k in range(min(ln, 1 << 20)):
            q = ptr + 24 * k
            got = None if e.peek(q) == 0 else (e.peek(q + 8), e.peek(q + 16))
            if (e.peek(q) not in (0, 1)) or got != o:
                return 'element %d' % k
        return None

    def site(self, c):
        return 'n %d %s' % (c.regs[12], 'some' if c.data else 'none')

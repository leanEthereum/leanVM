# Wave T3's new contracts (`ProofF/Shared/Contracts/VecRuntime.lean`) at every dynamic call of the fixtures:
# `BoxNewUninitC`, `CloneEC` (T3's form: the source a slice off the free heap), `FromElemEC`, `Frobenius8C`.
# `RingWeightDropC` is never reached on the fixtures (`wt3.py rwdrop`). Mutations: `t3-box-size` (the reference's
# block `alignSize 64`), `t3-clone-cap0` (capacity `0`), `t3-fromelem-one` (elements `(1, 0)`), `t3-frob-short`
# (`8 p - 1` squarings).
from contracts.common import Contract, read_ok, dst_ok, apart, stop_exact, in_window, off_free, STACKLIM, MUT
from contracts.t2c import sret_ok, live_sizes
from llff import align_size

M64 = (1 << 64) - 1


def reduce(p):
    lo = p & M64; hi = p >> 64
    v = hi ^ (hi >> 63) ^ (hi >> 61) ^ (hi >> 60)
    return lo ^ v ^ ((v << 1) & M64) ^ ((v << 3) & M64) ^ ((v << 4) & M64)


def spread(a):
    return sum(((a >> k) & 1) << (2 * k) for k in range(64))


def esquare(a):
    s0 = spread(a[0]); s1 = spread(a[1])
    return (reduce(s0 ^ s1), reduce((s1 << 1) & ((1 << 128) - 1)))


class BoxNewUninitC(Contract):
    name = 'BoxNewUninitC'
    modules = ('Alloc.Boxed.BoxNewUninit',)
    shape = 'alloc'
    stops = True

    def size(self):
        return align_size(64 if 't3-box-size' in MUT else 80)

    def post(self, c, r):
        return 'unaligned' if r[10] % 8 else None

    def bufs(self, c, r):
        return [(r[10], self.size())]

    def P(self, c):
        return self.size()

    def D(self, c):
        return self.size()

    def stop(self, c, x, mem):
        return stop_exact(c, x, self.P(c), False)


class CloneEC(Contract):
    name = 'CloneEC'
    modules = ('Alloc.Vec.VecE.AsClone.Clone',)
    shape = 'alloc'
    stops = True

    def pre(self, c):
        res, src, n, sp = c.regs[10], c.regs[11], c.regs[12], c.sp
        r = sret_ok(c)
        if r:
            return r
        if 16 * n > (1 << 63) - 1:
            return 'too long'
        if n and (src % 8 or not in_window(src, 16 * n) or not (src + 16 * n <= STACKLIM or sp <= src)):
            return 'ESliceH'
        if not off_free(live_sizes(c), src, 16 * n):
            return 'src in a free hole'
        if n and not apart(res, 24, src, 16 * n):
            return 'sret overlaps src'
        return None

    def snap(self, c):
        n = c.regs[12]
        return None if n > 1 << 20 else [(c.emu.peek(c.regs[11] + 16 * k), c.emu.peek(c.regs[11] + 16 * k + 8))
                                          for k in range(n)]

    def post(self, c, r):
        e, res, n = c.emu, c.regs[10], c.regs[12]
        want_cap = 0 if 't3-clone-cap0' in MUT else n
        if e.peek(res) != want_cap or e.peek(res + 16) != n:
            return 'header'
        ptr = e.peek(res + 8)
        if [(e.peek(ptr + 16 * k), e.peek(ptr + 16 * k + 8)) for k in range(n)] != c.data:
            return 'contents'
        return None

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 24

    def bufs(self, c, r):
        return [(c.emu.peek(c.regs[10] + 8), align_size(16 * c.regs[12]))]

    def P(self, c):
        return align_size(16 * c.regs[12])

    def D(self, c):
        return self.P(c)

    def stop(self, c, x, mem):
        return stop_exact(c, x, self.P(c), False)


class FromElemEC(Contract):
    name = 'FromElemEC'
    modules = ('Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal',)
    shape = 'alloc'
    stops = True

    def pre(self, c):
        r = sret_ok(c)
        if r:
            return r
        return None if 16 * c.regs[11] <= (1 << 63) - 1 else 'too many'

    def post(self, c, r):
        e, res, n = c.emu, c.regs[10], c.regs[11]
        if e.peek(res) != n or e.peek(res + 16) != n:
            return 'header'
        ptr = e.peek(res + 8)
        z = (1, 0) if 't3-fromelem-one' in MUT else (0, 0)
        for k in range(min(n, 1 << 20)):
            if (e.peek(ptr + 16 * k), e.peek(ptr + 16 * k + 8)) != z:
                return 'element %d' % k
        return None

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 24

    def bufs(self, c, r):
        n = c.regs[11]
        return [] if n == 0 else [(c.emu.peek(c.regs[10] + 8), align_size(16 * n))]

    def P(self, c):
        n = c.regs[11]
        return 0 if n == 0 else align_size(16 * n)

    def D(self, c):
        return self.P(c)

    def stop(self, c, x, mem):
        return stop_exact(c, x, self.P(c), False)

    def site(self, c):
        return 'n %d' % c.regs[11] if c.regs[11] < 4 else 'n >= 4'


class Frobenius8C(Contract):
    name = 'Frobenius8C'
    modules = ('Verifier.RingSwitch.Frobenius8',)

    def pre(self, c):
        return None if 8 * c.regs[12] < 1 << 64 else '8 p wraps'

    def post(self, c, r):
        v = (c.regs[10], c.regs[11])
        p = c.regs[12]
        for _ in range(8 * p - (1 if 't3-frob-short' in MUT and p else 0)):
            v = esquare(v)
        return None if (r[10], r[11]) == v else 'value'

    def site(self, c):
        return 'p %d' % c.regs[12]

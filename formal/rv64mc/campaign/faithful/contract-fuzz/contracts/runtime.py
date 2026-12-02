# `<Vec<E> as Clone>::clone` (`CloneEC`): a small `alloc` contract with an exact stop, the negative controls of the
# heap post's checks (`clone-shape-none`, `clone-D-low`, `clone-P-low`).
from contracts.common import Contract, read_ok, dst_ok, apart, stop_exact, MUT
from llff import align_size


class CloneEC(Contract):
    """`clone(out, src, len)` (the slice's `to_vec`): `out` 24 bytes on the caller's stack or in the heap, the
    `16 len` bytes at `src` readable, apart; on return `out` is a `Vec<E>` with `cap = len = len` whose buffer, one
    new block of `alignSize (16 len)` bytes (also for `len = 0`), holds the source's bytes. Peak and drift
    `alignSize (16 len)`; the stop exact: `a0 = 2` only without `Room` at that peak."""
    name = 'CloneEC'
    modules = ('Alloc.Vec.VecE.AsClone.Clone',)
    stops = True

    def pre(self, c):
        out, src, n, sp = c.regs[10], c.regs[11], c.regs[12], c.sp
        if n >= 1 << 59:
            return 'len too large'
        if out % 8 or not dst_ok(sp, out, 24):
            return 'out'
        if not read_ok(sp, src, 16 * n):
            return 'ReadOk src'
        if not apart(out, 24, src, 16 * n):
            return 'out overlaps src'
        return None

    def snap(self, c):
        n = c.regs[12]
        return None if n > 1 << 20 else c.emu.get_bytes(c.regs[11], 16 * n)

    def post(self, c, r):
        e, out, n = c.emu, c.regs[10], c.regs[12]
        if e.peek(out) != n or e.peek(out + 16) != n:
            return 'cap %d len %d, want %d' % (e.peek(out), e.peek(out + 16), n)
        if c.data is None:
            return 'too large to check'
        if e.get_bytes(e.peek(out + 8), 16 * n) != c.data:
            return 'contents differ'
        return None

    def out(self, c, a):
        return c.regs[10] // 8 * 8 <= a < c.regs[10] + 24

    def bufs(self, c, r):
        return [(c.emu.peek(c.regs[10] + 8), align_size(16 * c.regs[12]))]

    def D(self, c):
        return align_size(16 * c.regs[12]) - (8 if 'clone-D-low' in MUT else 0)

    def P(self, c):
        return align_size(16 * c.regs[12]) - (8 if 'clone-P-low' in MUT else 0)

    def stop(self, c, x, mem):
        return stop_exact(c, x, self.P(c), False)

    @property
    def shape(self):
        return 'none' if 'clone-shape-none' in MUT else 'alloc'

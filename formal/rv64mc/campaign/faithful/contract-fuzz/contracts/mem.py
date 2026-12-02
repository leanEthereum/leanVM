# `memcpy` (`MemcpyGH`, `BytecodeNew/Cut.lean`) and `memset` (`MemsetH`, `BytecodeNew/Defs.lean`, and the planned
# `MemsetGH`: the destination in the heap or the caller's stack, `DstOk`). `MUT` names a deliberate mutation.
from contracts.common import Contract, read_ok, dst_ok, in_heap, apart, MUT


def _edge_bytes(e, dst, n):
    """The bytes of the doublewords that `[dst, dst + n)` touches but does not cover."""
    if n == 0:
        return b'', b''
    lo, hi = dst // 8 * 8, (dst + n + 7) // 8 * 8
    return e.get_bytes(lo, dst - lo), e.get_bytes(dst + n, hi - dst - n)


class MemcpyGH(Contract):
    """`memcpy(dst, src, n)`, general: `src` readable, `dst` in the heap or the caller's stack, apart; the bytes
    copied, every other byte outside the stack kept; writes its stack and `[dst / 8 * 8, dst + n)`; no stop."""
    name = 'MemcpyGH'
    modules = ('Memcpy', 'CompilerBuiltins.Mem.Memcpy')

    def pre(self, c):
        dst, src, n, sp = c.regs[10], c.regs[11], c.regs[12], c.sp
        if not read_ok(sp, src, n):
            return 'ReadOk src'
        if not dst_ok(sp, dst, n):
            return 'DstOk dst'
        if not apart(dst, n, src, n):
            return 'overlap'
        return None

    def snap(self, c):
        dst, src, n = c.regs[10], c.regs[11], c.regs[12]
        if n > 1 << 24:
            return None
        return c.emu.get_bytes(src, n), _edge_bytes(c.emu, dst, n)

    def post(self, c, r):
        if c.data is None:
            return 'too large to check'
        dst, n = c.regs[10], c.regs[12]
        want, edges = c.data
        got = c.emu.get_bytes(dst, n)
        if 'memcpy-post-off1' in MUT:
            want = want[1:] + b'\0'
        if got != want:
            k = next(i for i in range(n) if got[i] != want[i])
            return 'byte %d of %d differs' % (k, n)
        if _edge_bytes(c.emu, dst, n) != edges:
            return 'a byte beside the destination changed'
        return None

    def out(self, c, a):
        dst, n = c.regs[10], c.regs[12]
        return dst // 8 * 8 <= a < dst + n

    def site(self, c):
        dst, src, n = c.regs[10], c.regs[11], c.regs[12]
        return 'dst %s; src %s' % (c.region(dst, n), c.region(src, n))


class MemsetBase(Contract):
    modules = ('Memset',)

    def snap(self, c):
        dst, n = c.regs[10], c.regs[12]
        return None if n > 1 << 24 else _edge_bytes(c.emu, dst, n)

    def post(self, c, r):
        if c.data is None:
            return 'too large to check'
        dst, v, n = c.regs[10], c.regs[11] & 0xff, c.regs[12]
        got = c.emu.get_bytes(dst, n)
        if got != bytes([v]) * n:
            return 'a byte is not c'
        if _edge_bytes(c.emu, dst, n) != c.data:
            return 'a byte beside the destination changed'
        return None


class MemsetH(MemsetBase):
    """`memset(dst, c, n)` (exists): `InHeap dst n`; the `n` bytes are `c`'s low byte; writes its stack and
    `[dst, dst + n)`; no stop."""
    name = 'MemsetH'
    expected_vacuous = True  # its `Pre` (`InHeap`) excludes the caller-stack calls `MemsetGH` covers

    def pre(self, c):
        return None if in_heap(c.regs[10], c.regs[12]) else 'InHeap dst'

    def out(self, c, a):
        dst, n = c.regs[10], c.regs[12]
        if 'memset-out-short' in MUT:
            n = max(0, n - 8)
        return dst <= a < dst + n


class MemsetGH(MemsetBase):
    """`memset(dst, c, n)`, general (planned): `DstOk dst n`; the post as `MemsetH`'s, the bytes beside the
    destination kept; writes its stack and `[dst / 8 * 8, dst + n)`; no stop."""
    name = 'MemsetGH'

    def pre(self, c):
        return None if dst_ok(c.sp, c.regs[10], c.regs[12]) else 'DstOk dst'

    def out(self, c, a):
        dst, n = c.regs[10], c.regs[12]
        if 'memset-out-short' in MUT:
            n = max(0, n - 8)
        return dst // 8 * 8 <= a < dst + n

    def site(self, c):
        dst, n = c.regs[10], c.regs[12]
        return '%s %s' % (c.region(dst, n), 'aligned' if dst % 8 == 0 else 'unaligned')

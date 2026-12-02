# Wave T1's contracts besides `MemcpyGH` and `MemsetGH` (`mem.py`): `MemmoveGH`, `MemcmpH` (`ProofF/Mem/Defs.lean`)
# and `KeccakFC` (`ProofF/Hash/KeccakF/Defs.lean`). `MUT` names a deliberate mutation.
import bcmodel
from contracts.common import Contract, read_ok, dst_ok, stop_abort, MUT
from contracts.mem import _edge_bytes


class MemmoveGH(Contract):
    """`memmove(dst, src, n)`: `src` readable, `dst` in the heap or the caller's stack, overlap allowed; every
    destination byte the source's before the call, every other byte outside the stack kept; writes its stack and
    `[dst / 8 * 8, dst + n)`; no stop."""
    name = 'MemmoveGH'
    modules = ('Memmove', 'CompilerBuiltins.Mem.Memmove')

    def pre(self, c):
        dst, src, n, sp = c.regs[10], c.regs[11], c.regs[12], c.sp
        if not read_ok(sp, src, n):
            return 'ReadOk src'
        if not dst_ok(sp, dst, n):
            return 'DstOk dst'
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
        if 'memmove-post-off1' in MUT:
            want = want[1:] + b'\0'
        if c.emu.get_bytes(dst, n) != want:
            return 'a destination byte differs'
        if _edge_bytes(c.emu, dst, n) != edges:
            return 'a byte beside the destination changed'
        return None

    def out(self, c, a):
        dst, n = c.regs[10], c.regs[12]
        return dst // 8 * 8 <= a < dst + n

    def site(self, c):
        dst, src, n = c.regs[10], c.regs[11], c.regs[12]
        return 'dst %s; src %s; %s' % (c.region(dst, n), c.region(src, n),
                                       'apart' if dst + n <= src or src + n <= dst else 'overlap')


class MemcmpH(Contract):
    """`memcmp(a, b, n)`: both readable; `a0` the difference of the first two bytes that differ, or zero; writes
    nothing; no stop."""
    name = 'MemcmpH'
    modules = ('Memcmp',)

    def pre(self, c):
        a, b, n, sp = c.regs[10], c.regs[11], c.regs[12], c.sp
        if not read_ok(sp, a, n):
            return 'ReadOk a'
        if not read_ok(sp, b, n):
            return 'ReadOk b'
        return None

    def snap(self, c):
        a, b, n = c.regs[10], c.regs[11], c.regs[12]
        return None if n > 1 << 24 else (c.emu.get_bytes(a, n), c.emu.get_bytes(b, n))

    def post(self, c, r):
        if c.data is None:
            return 'too large to check'
        want = 0
        for x, y in zip(*c.data):
            if x != y:
                want = (x - y) % (1 << 64)
                break
        if 'memcmp-neg' in MUT:
            want = -want % (1 << 64)
        return None if r[10] == want else 'value %x, want %x' % (r[10], want)

    def site(self, c):
        a, b, n = c.regs[10], c.regs[11], c.regs[12]
        return 'a %s; b %s' % (c.region(a, n), c.region(b, n))


class KeccakFC(Contract):
    """`keccak_f(state)`: the 25 lanes at `a0`, 8-aligned, in the heap or the caller's stack; on return
    `keccakFRust` of them; writes its stack and the state; no stop."""
    name = 'KeccakFC'
    modules = ('Verifier.Hash.KeccakF',)

    def pre(self, c):
        a = c.regs[10]
        if a % 8:
            return 'unaligned'
        return None if dst_ok(c.sp, a, 200) else 'DstOk state'

    def snap(self, c):
        return [c.emu.peek(c.regs[10] + 8 * k) for k in range(25)]

    def post(self, c, r):
        want = bcmodel.keccak_f(c.data)
        if 'keccakf-post-lane' in MUT:
            want = want[1:] + want[:1]
        got = [c.emu.peek(c.regs[10] + 8 * k) for k in range(25)]
        return None if got == want else 'lanes differ'

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 200

    def site(self, c):
        return c.region(c.regs[10], 200)


class AbortsH(Contract):
    """The panic stubs (`Runtime/Panics.lean`): never return; stop only with `a0 = 2`; write at most their stack."""
    name = 'AbortsH'
    modules = ('Core.Panicking.Panic', 'Core.Panicking.PanicBoundsCheck', 'Core.Slice.Index.SliceIndexFail',
               'Core.Result.UnwrapFailed', 'Core.Panicking.AssertFailedInner',
               'Core.Panicking.PanicConst.PanicConstDivByZero', 'Core.Panicking.AssertFailedUsizeUsize',
               'Alloc.Vec.VecAnyAny.Remove.AssertFailed', 'Alloc.Vec.VecAnyAny.SplitOff.AssertFailed',
               'Core.Panicking.PanicNounwindFmt', 'Rustc.RdlAllocErrorHandler', 'Rustc.RustAllocErrorHandler',
               'Alloc.Alloc.HandleAllocError', 'Core.Panicking.PanicFmt')
    stops = True

    def post(self, c, r):
        return 'returned'

    def stop(self, c, x, mem):
        return stop_abort(c, x)

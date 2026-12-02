# `keccak_hash` (`KeccakH`, `BytecodeNew/Cut.lean`), with `bcmodel.py`'s Python Keccak-256 as the reference.
from contracts.common import Contract, read_ok, apart, MUT
import bcmodel


class KeccakH(Contract):
    """`keccak_hash(out, data, n)`: `out` 8-aligned on the caller's stack (at or above `sp`, below `0xc0000000`),
    `data` readable, apart; the digest of the `n` bytes at `[out, out + 32)`; writes its stack and those 32 bytes;
    no stop. Mutation `keccak-out-heap` requires `out` in the heap instead, `keccak-post-off1` drops the last byte
    from the reference's input."""
    name = 'KeccakH'
    modules = ('Verifier.Hash.KeccakHash',)

    def pre(self, c):
        out, data, n, sp = c.regs[10], c.regs[11], c.regs[12], c.sp
        if 'keccak-out-heap' in MUT:
            if not (0x20000000 <= out and out + 32 <= 0x78000000):
                return 'out not in the heap (mutation)'
        elif not (out % 8 == 0 and sp <= out and out + 32 <= 0xc0000000):
            return 'out not 8-aligned on the caller stack'
        if not read_ok(sp, data, n):
            return 'ReadOk data'
        if not apart(out, 32, data, n):
            return 'out overlaps data'
        return None

    def snap(self, c):
        n = c.regs[12]
        return None if n > 1 << 24 else c.emu.get_bytes(c.regs[11], n)

    def post(self, c, r):
        if c.data is None:
            return 'too large to check'
        data = c.data[:-1] if 'keccak-post-off1' in MUT and c.data else c.data
        if c.emu.get_bytes(c.regs[10], 32) != bcmodel.keccak256(data):
            return 'digest differs (n=%d)' % len(c.data)
        return None

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 32

    def site(self, c):
        return 'out %s; data %s' % (c.region(c.regs[10], 32), c.region(c.regs[11], c.regs[12]))

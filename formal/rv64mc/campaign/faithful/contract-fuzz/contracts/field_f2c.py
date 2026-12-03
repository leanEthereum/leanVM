# Wave F2's `ScalerNewC` (`ProofF/Multilinear/ScalerNew/Defs.lean`) for the capture fuzzer, with a port of the
# Model's `Scaler.new` and `scaledNew` (`Model/Multilinear.lean`, `Model/Field.lean`). The slot at `a0` (24 bytes,
# 8-aligned, at or above `sp`, below the stack window's end), `r`'s limbs in `a1`, `a2`, `uses` in `a3`. On return:
# below 256 uses `Plain(r)` (tag word `2^64 - 1`, then `r`'s limbs) and no block; else the `Vec<E>` header
# `(1408, ptr, 1408)` and `scaledNew r` from `ptr`, the one new block `(ptr, alignSize(16 * 1408))`. Peak and drift
# `alignSize(16 * 1408)` from 256 uses on, else 0; it stops (`a0 = 2`) only without room for that peak (`stop_exact`
# with no Model failure). Mutations: `f2c-table` flips one bit of the reference's entry 37; `f2c-P` charges a peak of
# 0 at the table path; `f2c-own` returns no block.
from contracts.common import Contract, MUT, STACKTOP, stop_exact
from llff import align_size

M64 = (1 << 64) - 1
ZERO = (0, 0)
TAB = 16 * 1408


def times_x(v): return ((v << 1) & M64) ^ (0x1B if v >> 63 else 0)
def ltimes_x(p): return (times_x(p[0]), times_x(p[1]))
def ltimes_y(m): return (m[1], m[0] ^ times_x(m[1]))
def eadd(a, b): return (a[0] ^ b[0], a[1] ^ b[1])


def scaled_new(r):
    """`Model.scaledNew r`."""
    tables = [ZERO] * ((2 * 11) << 6)
    mono = r
    for t in range(2):
        power = mono
        for j in range(11):
            base = (t * 11 + j) * 64
            for bit in range(6):
                for low in range(1 << bit):
                    tables[base + ((1 << bit) | low)] = eadd(tables[base + low], power)
                power = ltimes_x(power)
        mono = ltimes_y(mono)
    if 'f2c-table' in MUT:
        tables[37] = (tables[37][0] ^ 1, tables[37][1])
    return tables


class ScalerNewC(Contract):
    name = 'ScalerNewC'
    modules = ('Verifier.Multilinear.Scaler.New',)
    shape = 'alloc'
    stops = True

    def table(self, c):
        return c.regs[13] >= 256

    def pre(self, c):
        a = c.regs[10]
        if a % 8:
            return 'slot not 8-aligned'
        if not (c.sp <= a and a + 24 <= STACKTOP):
            return 'slot not in the caller stack'
        return None

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 24

    def P(self, c):
        if 'f2c-P' in MUT:
            return 0
        return align_size(TAB) if self.table(c) else 0

    def D(self, c):
        return self.P(c)

    def site(self, c):
        return 'table' if self.table(c) else 'plain'

    def bufs(self, c, r):
        if not self.table(c) or 'f2c-own' in MUT:
            return []
        return [(c.emu.peek(c.regs[10] + 8), align_size(TAB))]

    def stop(self, c, x, mem):
        return stop_exact(c, x, self.P(c), False)

    def post(self, c, r):
        a, pk = c.regs[10], c.emu.peek
        rr = (c.regs[11], c.regs[12])
        if not self.table(c):
            if (pk(a), pk(a + 8), pk(a + 16)) != (M64, rr[0], rr[1]):
                return 'Plain differs'
            return None
        cap, ptr, ln = pk(a), pk(a + 8), pk(a + 16)
        if (cap, ln) != (1408, 1408):
            return 'header (%d, %d) not (1408, 1408)' % (cap, ln)
        want = scaled_new(rr)
        for k in range(1408):
            if (pk(ptr + 16 * k), pk(ptr + 16 * k + 8)) != want[k]:
                return 'table entry %d differs' % k
        return None


ALL = {'scaler_new': [ScalerNewC()]}

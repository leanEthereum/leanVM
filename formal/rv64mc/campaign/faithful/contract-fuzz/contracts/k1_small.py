# Wave K1's two small leaves: `SegmentsC` (`ProofF/Keccak/Segments.lean`) and `ZipNewC` (`ProofF/Keccak/ZipNew.lean`).
# `MUT` names a deliberate mutation (`k1-segments-lt`, `k1-zip-floor`, `k1-zip-index`).
from contracts.common import Contract, read_ok, dst_ok, in_window, MUT

M = (1 << 64) - 1


class SegmentsC(Contract):
    """`KeccakShape::segments(&self)`: `a0` 8-aligned, its 16 bytes in a window; `a0` the Model's segments of the
    shape's `depth`; writes its stack only; no stop."""
    name = 'SegmentsC'
    modules = ('Verifier.Keccak.KeccakShape.Segments',)

    def pre(self, c):
        a = c.regs[10]
        if a % 8 or not in_window(a, 16):
            return 'shape'
        return None

    def snap(self, c):
        return c.emu.peek(c.regs[10] + 8)

    def post(self, c, r):
        d, n = c.data, 0
        for s in range(1, 25):
            if not (((s * d) & M) < 24 if 'k1-segments-lt' in MUT else ((s * d) & M) <= 24):
                break
            n += 1
        return None if r[10] == n else 'segments %d, want %d (depth %d)' % (r[10], n, d)


class ZipNewC(Contract):
    """`Zip<Chunks<E>, Iter<E>>::new`: the slot (56 bytes, `DstOk`) and the `Chunks` (24 bytes, `ReadOk`) 8-aligned,
    the chunk size nonzero; the slot holds the `Chunks`, the `Iter`, `0` and `zipLen`; writes its stack and the
    slot; no stop."""
    name = 'ZipNewC'
    modules = ('Core.Iter.Adapters.Zip.ZipChunksEIterE.AsZipImplChunksEIterE.New',)

    def pre(self, c):
        d, s, sp = c.regs[10], c.regs[11], c.sp
        if d % 8 or not dst_ok(sp, d, 56):
            return 'slot'
        if s % 8 or not read_ok(sp, s, 24):
            return 'chunks'
        if c.emu.peek(s + 16) == 0:
            return 'chunk size 0'
        return None

    def snap(self, c):
        s = c.regs[11]
        return [c.emu.peek(s + o) for o in (0, 8, 16)]

    def post(self, c, r):
        d, p, e = c.regs[10], c.regs[12], c.regs[13]
        w = c.data
        a = w[1] // w[2] + (0 if w[1] % w[2] == 0 or 'k1-zip-floor' in MUT else 1)
        want = w + [p, e, 1 if 'k1-zip-index' in MUT else 0, min(a, ((e - p) & M) >> 4)]
        got = [c.emu.peek(d + 8 * k) for k in range(7)]
        return None if got == want else 'zip %s, want %s' % (got, want)

    def out(self, c, a):
        d = c.regs[10]
        return d // 8 * 8 <= a < d + 56

    def site(self, c):
        return 'slot %s; chunks %s' % (c.region(c.regs[10], 56), c.region(c.regs[11], 24))


CONTRACTS = {'k1small': [SegmentsC(), ZipNewC()]}

# Track F's drafted contracts of wave F3 beyond the five frozen at `0cd273a88b`, for the capture fuzzer:
# `StackPointC` (`Shared/Contracts/StackPoint.lean`) and `StackClaimsDropC`
# (`ProofF/Drop/DropGlueVecStackClaimsDefs.lean`).
#
# `StackPointC.pre` checks each Lean conjunct: `own = []` (capture's alloc shape owns nothing), `SlotH` (`slot_h`),
# `PlacementAtH` (read; `variables < 2^64` holds of a word), the placement's alignment and `ReadOk`, its `KeptH`,
# `ESliceH` (`eslice`), the point's `KeptH`, `stack_log` in `a4` (a word), `variables <= stack_log`, the slot apart
# from the placement and from a nonempty point. Its post: the result `Vec<E>` against the port of
# `Model.PlacementRust.stackPoint`, the placement and the point unchanged; peak and drift `stackPointP`.
#
# `StackClaimsDropC.pre` reads `StackClaimsAtH` from memory: the outer header (80-byte elements), each weight by its
# tag word (`Eq` at `2^63`, its point at 8; `Ring` at `2^63 + 1`, its `RingWeight` at 8; otherwise `PlacedRing`, its
# `RingWeight` at 0, the tag word its point's capacity), each `Vec` header's blocks; the blocks distinct and in use,
# the header where `HdrAtN` says. Post: exactly those blocks freed, the header kept (capture's `consume` check).
#
# Mutations: `f3b-sp-sel` shifts the reference's selector by one more bit; `f3b-sp-P` drops the selector's buffer
# from the peak; `drops-own-short` (k1_drops) drops the last owned block.
from contracts.common import MUT, read_ok
from contracts.field_f1 import eslice, elems
from contracts.field_f3 import AllocF3, slot_h, kept_h, first, evec
from contracts.k1_drops import DropBase, vec_blocks
from llff import align_size

NICHE = 1 << 63


def alloc_p(n):
    return 0 if n == 0 else align_size(n)


def stack_point(variables, index, pt, stack_log):
    """`Model.PlacementRust.stackPoint`: the point, then `stack_log - variables` bits of `index >> variables`."""
    sel = index >> ((variables + (1 if 'f3b-sp-sel' in MUT else 0)) % 64)
    d = max(stack_log - variables, 0)
    return list(pt) + [((sel >> (b % 64)) & 1, 0) for b in range(d)]


class StackPointC(AllocF3):
    name = 'StackPointC'
    modules = ('Verifier.Multilinear.Placement.StackPoint',)
    shape = 'alloc'

    def pre(self, c):
        a, q, p, n, s = c.regs[10], c.regs[11], c.regs[12], c.regs[13], c.regs[14]
        if q % 8 or not read_ok(c.sp, q, 16):
            return 'placement not readable'
        r = first(slot_h(c, a, 24), kept_h(c, q, 16), eslice(c, p, n), kept_h(c, p, 16 * n))
        if r is not None:
            return r
        if c.emu.peek(q) > s:
            return 'variables %d above stack_log %d' % (c.emu.peek(q), s)
        if not (a + 24 <= q or q + 16 <= a):
            return 'slot overlaps the placement'
        if n and not (a + 24 <= p or p + 16 * n <= a):
            return 'slot overlaps the point'
        return None

    def snap(self, c):
        q = c.regs[11]
        return c.emu.peek(q), c.emu.peek(q + 8), elems(c, c.regs[12], c.regs[13]), c.regs[14]

    def P(self, c):
        v, _, pt, s = c.data
        d = max(s - v, 0)
        return (0 if 'f3b-sp-P' in MUT else alloc_p(16 * d)) + alloc_p(16 * (len(pt) + d))

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 24

    def post(self, c, r):
        pk = c.emu.peek
        if (pk(c.regs[11]), pk(c.regs[11] + 8)) != c.data[:2] or elems(c, c.regs[12], c.regs[13]) != c.data[2]:
            return 'placement or point changed'
        return evec(c, c.regs[10], stack_point(*c.data))[0]

    def bufs(self, c, r):
        return evec(c, c.regs[10], stack_point(*c.data))[1]

    def site(self, c):
        return 'slot %s, placement %s, point %s, n %d, d %d' % (
            c.region(c.regs[10], 24), c.region(c.regs[11], 16), c.region(c.regs[12], 16 * c.regs[13]), c.regs[13],
            c.regs[14] - c.emu.peek(c.regs[11]))


class StackClaimsDropC(DropBase):
    """`drop<Vec<(StackWeight, E)>>`: the outer buffer (80-byte elements) and each weight's buffers."""
    name = 'StackClaimsDropC'
    modules = ('Core.Ptr.DropGlueVecTStackWeightEE',)
    N = 24

    def blocks(self, c):
        e = c.emu
        v = vec_blocks(e, c.regs[10], 80)
        if isinstance(v, str):
            return v
        cap, ptr, ln, buf = v
        bs = list(buf)
        for k in range(ln):
            w = ptr + 80 * k
            tag = e.peek(w)
            hs = [w + 8] if tag == NICHE else [w + 8, w + 32] if tag == NICHE + 1 else [w, w + 24]
            for h in hs:
                x = vec_blocks(e, h, 16)
                if isinstance(x, str):
                    return x
                bs += x[3]
        return bs


ALL = {'stack_point': [StackPointC()], 'stack_claims_drop': [StackClaimsDropC()]}

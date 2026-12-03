# Track F's contracts of wave F3 beyond the five frozen at `0cd273a88b`, for the capture fuzzer and `f3_states.py`:
# `StackPointC` (`Shared/Contracts/StackPoint.lean`), `StackClaimsDropC`
# (`ProofF/Drop/DropGlueVecStackClaimsDefs.lean`) and `ExtendClaimsC` (`Shared/Contracts/ExtendClaims.lean`).
#
# `StackPointC.pre` checks each Lean conjunct: `own = []` (capture's alloc shape owns nothing), `SlotH` (`slot_h`),
# `PlacementAtH` (read; `variables < 2^64` holds of a word), the placement's alignment and `ReadOk`, its `KeptH`,
# `ESliceH` (`eslice`), the point's `KeptH` and, when nonempty, `OffFree` (`off_free`), `stack_log` in `a4` (a word),
# `variables <= stack_log`, the slot apart from the placement and from a nonempty point. Its post: the result `Vec<E>`
# against the port of `Model.PlacementRust.stackPoint`, the placement and the point unchanged; peak and drift
# `stackPointP`.
#
# `StackClaimsDropC.pre` reads `StackClaimsAtH` from memory: the outer header (80-byte elements), each weight by its
# tag word (`Eq` at `2^63`, its point at 8; `Ring` at `2^63 + 1`, its `RingWeight` at 8; otherwise `PlacedRing`, its
# `RingWeight` at 0, the tag word its point's capacity), each `Vec` header's blocks; the blocks distinct and in use,
# the header where `HdrAtN` says. Post: exactly those blocks freed, the header kept (capture's `consume` check).
#
# Mutations: `f3b-sp-sel` shifts the reference's selector by one more bit; `f3b-sp-P` drops the selector's buffer
# from the peak; `f3b-sp-nooff` drops `StackPointPre`'s `OffFree` conjunct; `f3b-sp-noapart` drops `StackPointPre`'s
# slot-apart-from-the-point conjunct; `drops-own-short` (k1_drops) drops the last owned block; `f3b-ext-cap` expects
# one capacity more than `capTo`'s; `f3b-ext-noapart` drops `ExtendClaimsPre`'s header-apart-from-the-claims
# conjunct; `f3b-ext-fail-lt` states `Fail` with `<` for `≤`; `f3b-ext-bufs-short` drops the last block from the
# live-set check's `bufs`; `f3-stop-P` (field_f3) evaluates `ExtendClaimsC`'s exact stop at a quarter of `extendP`.
from contracts.common import MUT, read_ok, stop_exact, off_free
from contracts.field_f1 import eslice, elems
from contracts.field_f3 import AllocF3, slot_h, kept_h, first, evec
from contracts.k1_drops import DropBase, vec_blocks, hdr_ok, blocks_ok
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
        if n and not off_free({b: v[0] for b, v in c.cap.live.items()}, p, 16 * n) and 'f3b-sp-nooff' not in MUT:
            return 'point not OffFree (not in one block in use, nor off the heap and the static)'
        if c.emu.peek(q) > s:
            return 'variables %d above stack_log %d' % (c.emu.peek(q), s)
        if not (a + 24 <= q or q + 16 <= a):
            return 'slot overlaps the placement'
        if n and not (a + 24 <= p or p + 16 * n <= a) and 'f3b-sp-noapart' not in MUT:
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


def cap_to(c, n):
    """`capTo`: `grow_one`'s chain from capacity `c` until it holds `n`."""
    while n > c:
        c = max(2 * c, 4)
    return c


def grows_p(sz, c, n):
    """`growsP`."""
    t = 0
    while n > c:
        c = max(2 * c, 4)
        t += align_size(sz * c)
    return t


def stack_point_p(n, d):
    return alloc_p(16 * d) + alloc_p(16 * (n + d))


class ExtendClaimsC(AllocF3):
    """`walk`'s claim loop (`Shared/Contracts/ExtendClaims.lean`, draft). `pre` checks: `HdrH` of `self` (`hdr_ok`
    against `self`'s own blocks), `StackClaimsAtH` (`StackClaimsDropC.blocks`: each header's `len <= cap`, its
    buffer's block), `own` distinct and in use, the iterator 8-aligned and readable, `end = ptr + 48 n`, the claims'
    array readable, kept and apart from `self`'s header, each claim's point's blocks in use, not owned, apart from the
    header; the layout 8-aligned, readable, kept, apart from the header, its placements' buffer in use, not owned and
    apart from the header, each placement's tag `0` or `1`; every placement a claim names fits `stack_log`. Of
    `LayoutAtH` only the parts the code reads (`placements`, `stack_log`) are checked; the rest is the caller's.
    Mutation `f3b-ext-cap` pins the capacity one regrowth short."""
    name = 'ExtendClaimsC'
    modules = ('Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45',)
    shape = 'alloc'

    def read(self, c):
        e, it = c.emu, c.regs[11]
        ptr, end, lp = e.peek(it), e.peek(it + 8), e.peek(it + 16)
        if (end - ptr) % 48 or end < ptr:
            return 'iterator not a whole number of claims'
        n = (end - ptr) // 48
        if n > 1 << 16 or any(e.peek(ptr + 48 * k + 16) > 1 << 16 for k in range(n)):
            return 'claims above the fuzzer\'s bound'
        claims = [(e.peek(ptr + 48 * k + 24), elems(c, e.peek(ptr + 48 * k + 8), e.peek(ptr + 48 * k + 16)),
                   (e.peek(ptr + 48 * k + 32), e.peek(ptr + 48 * k + 40))) for k in range(n)]
        pp, pn = e.peek(lp + 0x68), e.peek(lp + 0x70)
        if pn > 1 << 16:
            return 'placements above the fuzzer\'s bound'
        pls = []
        for k in range(pn):
            tag = e.peek(pp + 24 * k)
            if tag not in (0, 1):
                return 'placement tag %d' % tag
            pls.append((e.peek(pp + 24 * k + 8), e.peek(pp + 24 * k + 16)) if tag else None)
        return ptr, n, lp, claims, pls, e.peek(lp + 0xa8)

    def self_blocks(self, c, a):
        return StackClaimsDropC.blocks(self, c) if a == c.regs[10] else None

    def pre(self, c):
        a = c.regs[10]
        own = StackClaimsDropC.blocks(self, c)
        if isinstance(own, str):
            return own
        r = blocks_ok(c, own)
        if r:
            return r
        if not hdr_ok(c, a, 24, own):
            return 'HdrH of self'
        it = c.regs[11]
        if it % 8 or not read_ok(c.sp, it, 24):
            return 'iterator not readable'
        v = self.read(c)
        if isinstance(v, str):
            return v
        ptr, n, lp, claims, pls, slog = v
        e = c.emu
        if n:
            if ptr % 8 or not read_ok(c.sp, ptr, 48 * n):
                return 'claims not readable'
            r = kept_h(c, ptr, 48 * n)
            if r:
                return r
            if not (a + 24 <= ptr or ptr + 48 * n <= a) and 'f3b-ext-noapart' not in MUT:
                return 'self header overlaps the claims'
        if lp % 8 or not read_ok(c.sp, lp, 192):
            return 'layout not readable'
        r = kept_h(c, lp, 192)
        if r:
            return r
        if not (a + 24 <= lp or lp + 192 <= a):
            return 'self header overlaps the layout'
        bs = []
        for k in range(n):
            w = vec_blocks(e, ptr + 48 * k, 16)
            if isinstance(w, str):
                return w
            bs += w[3]
        w = vec_blocks(e, lp + 0x60, 24)
        if isinstance(w, str):
            return w
        bs += w[3]
        for b, s_ in bs:
            lv = c.cap.live.get(b)
            if lv is None or lv[0] != s_ or (b, s_) in own:
                return 'block %x+%d not in use or owned' % (b, s_)
            if not (a + 24 <= b or b + s_ <= a):
                return 'self header inside a claim\'s or the layout\'s block'
        for col, pt, _ in claims:
            if col < len(pls) and pls[col] is not None and pls[col][0] > slog:
                return 'placement variables %d above stack_log %d' % (pls[col][0], slog)
        return None

    def snap(self, c):
        e, a = c.emu, c.regs[10]
        cap, ptr, ln = e.peek(a), e.peek(a + 8), e.peek(a + 16)
        old = [e.peek(ptr + 8 * k) for k in range(10 * ln)]
        own = StackClaimsDropC.blocks(self, c)
        inner = own[1:] if cap else own
        return cap, ln, old, self.read(c), own, [(b, [e.peek(b + o) for o in range(0, n, 8)]) for b, n in inner]

    def new(self, c):
        ptr, n, lp, claims, pls, slog = c.data[3]
        out = []
        for col, pt, val in claims:
            if col < len(pls) and pls[col] is not None:
                v, idx = pls[col]
                out.append((stack_point(v, idx, pt, slog), val))
        return out

    def fail(self, c):
        ptr, n, lp, claims, pls, slog = c.data[3]
        if 'f3b-ext-fail-lt' in MUT:
            return any(col > len(pls) for col, _, _ in claims)
        return any(col >= len(pls) for col, _, _ in claims)

    def stop(self, c, x, mem):
        return stop_exact(c, x, self.P(c) // 4 if 'f3-stop-P' in MUT else self.P(c), self.fail(c))

    def lean_bufs(self, c):
        """The post's `bufs`: every block the result owns (`StackClaimsAtH` read at the return)."""
        bs = StackClaimsDropC.blocks(self, c)
        return bs[:-1] if 'f3b-ext-bufs-short' in MUT and bs else bs

    def P(self, c):
        cap, ln = c.data[0], c.data[1]
        ptr, n, lp, claims, pls, slog = c.data[3]
        cost = sum(stack_point_p(len(pt), max(slog - pls[col][0], 0))
                   for col, pt, _ in claims if col < len(pls) and pls[col] is not None)
        return grows_p(80, cap, ln + len(self.new(c))) + cost

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 24

    def post(self, c, r):
        if self.fail(c):
            return 'returned where a column is past the placements'
        e, a = c.emu, c.regs[10]
        cap0, ln0, old = c.data[:3]
        new = self.new(c)
        cap, ptr, ln = e.peek(a), e.peek(a + 8), e.peek(a + 16)
        want_cap = cap_to(cap0, ln0 + len(new)) + (1 if 'f3b-ext-cap' in MUT else 0)
        if ln != ln0 + len(new) or cap != want_cap:
            return 'header (cap %d, len %d), want (%d, %d)' % (cap, ln, want_cap, ln0 + len(new))
        if [e.peek(ptr + 8 * k) for k in range(10 * ln0)] != old:
            return 'old claims changed'
        for b, ws in c.data[5]:
            if [e.peek(b + 8 * k) for k in range(len(ws))] != ws:
                return 'an old claim\'s buffer at %x changed' % b
        for k, (pt, val) in enumerate(new):
            w = ptr + 80 * (ln0 + k)
            if e.peek(w) != NICHE:
                return 'claim %d not an Eq weight' % k
            if evec(c, w + 8, pt)[0] is not None:
                return 'claim %d point differs' % k
            if (e.peek(w + 64), e.peek(w + 72)) != val:
                return 'claim %d value differs' % k
        return None

    def bufs(self, c, r):
        after = StackClaimsDropC.blocks(self, c)
        before = set(c.data[4]) if not isinstance(c.data[4], str) else set()
        return [b for b in after if b not in before]

    def own(self, c):
        return list(c.data[4]) if c.data else StackClaimsDropC.blocks(self, c)

    def site(self, c):
        v = self.read(c)
        if isinstance(v, str):
            return v
        return 'self %s, claims %d, placements %d' % (c.region(c.regs[10], 24), v[1], len(v[4]))


ALL = {'stack_point': [StackPointC()], 'stack_claims_drop': [StackClaimsDropC()], 'extend_claims': [ExtendClaimsC()]}

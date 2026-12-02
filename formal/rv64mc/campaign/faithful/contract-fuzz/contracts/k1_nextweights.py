# Wave K1: `verify_layer`'s `from_iter` (`NextWeightsC`, `ProofF/Keccak/NextWeights/Defs.lean`), checked at every
# dynamic call by `capture.py --contracts k1nextweights`. Shape `alloc`, owning nothing; it may stop (the
# allocation's `Err`). Mutations: `nw-post-swap` swaps the reference's two factors' roles (lane by `j % 64`),
# `nw-bufs-none` claims no block returned (provenance), and `nw-P-low` states a peak one doubleword short of the
# buffer's `alignSize` (the peak bound). Standard library only.
from contracts.common import Contract, MUT, stop_exact
from contracts.field import e_mul
from llff import align_size

STACKTOP = 0xc0000000


def stable(live, sp, a, n):
    """`StableAt live sp a n`: 8-aligned, on the caller's stack, or inside a block in use."""
    if a % 8:
        return False
    if sp <= a and a + n <= STACKTOP:
        return True
    return any(b <= a and a + n <= b + s for b, (s, _) in live.items())


def nw_p(s, e):
    return align_size(16 * (e - s)) if s < e else 0


class NextWeightsC(Contract):
    name = 'NextWeightsC'
    modules = ('Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter',)
    shape = 'alloc'
    stops = True

    def args(self, c):
        e = c.emu
        it = c.regs[11]
        return dict(it=it, ws=e.peek(it), hdr=e.peek(it + 8), s=e.peek(it + 16), e=e.peek(it + 24))

    def pre(self, c):
        live, sp, slot = c.cap.live, c.sp, c.regs[10]
        a = self.args(c)
        em = c.emu
        if not (sp <= slot and slot + 24 <= STACKTOP and slot % 8 == 0):
            return 'slot'
        if not stable(live, sp, a['it'], 32):
            return 'iterator'
        if not stable(live, sp, a['ws'], 400):
            return 'lane_weights'
        if not stable(live, sp, a['hdr'], 24):
            return 'eq_z header'
        cap, ptr, ln = em.peek(a['hdr']), em.peek(a['hdr'] + 8), em.peek(a['hdr'] + 16)
        if ln > cap or ln < 64:
            return 'eq_z length %d cap %d' % (ln, cap)
        if cap and (ptr not in live or live[ptr][0] != align_size(16 * cap)):
            return 'eq_z buffer not a block in use'
        if a['e'] > 1600:
            return 'end %d' % a['e']
        return None

    def snap(self, c):
        a = self.args(c)
        em = c.emu
        hdr = a['hdr']
        zp = em.peek(hdr + 8)
        ws = [(em.peek(a['ws'] + 16 * k), em.peek(a['ws'] + 16 * k + 8)) for k in range(25)]
        zs = [(em.peek(zp + 16 * k), em.peek(zp + 16 * k + 8)) for k in range(64)]
        out = []
        for j in range(a['s'], a['e']):
            x, y = ws[j // 64], zs[j % 64]
            if 'nw-post-swap' in MUT:
                x = ws[j % 25]
            out.append(e_mul(x[0], x[1], y[0], y[1]))
        return dict(want=out, s=a['s'], e=a['e'])

    def post(self, c, r):
        em, slot = c.emu, c.regs[10]
        cap, ptr, ln = em.peek(slot), em.peek(slot + 8), em.peek(slot + 16)
        want = c.data['want']
        if ln != len(want) or cap < ln:
            return 'len %d cap %d want %d' % (ln, cap, len(want))
        for k, w in enumerate(want):
            if (em.peek(ptr + 16 * k), em.peek(ptr + 16 * k + 8)) != w:
                return 'element %d differs' % k
        if cap and ptr % 8:
            return 'buffer misaligned'
        return None

    def stop(self, c, x, mem):
        # `HeapStop` at `nwP`: `a0 = 2` and no `Room` (no Model failure: `Pre` excludes the panics)
        return stop_exact(c, x, self.P(c), False)

    def bufs(self, c, r):
        if 'nw-bufs-none' in MUT:
            return []
        em, slot = c.emu, c.regs[10]
        cap, ptr = em.peek(slot), em.peek(slot + 8)
        return [(ptr, align_size(16 * cap))] if cap else []

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 24

    def P(self, c):
        p = nw_p(c.data['s'], c.data['e']) if c.data else 0
        return max(0, p - 16) if 'nw-P-low' in MUT else p

    def D(self, c):
        return nw_p(c.data['s'], c.data['e']) if c.data else 0

    def site(self, c):
        a = self.args(c)
        return 'it %s; ws %s; hdr %s; s %d e %d' % (c.region(a['it'], 32), c.region(a['ws'], 400),
                                                     c.region(a['hdr'], 24), a['s'], a['e'])


CONTRACTS = {'k1nextweights': [NextWeightsC()]}

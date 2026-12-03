# Wave L1's contracts (`ProofF/Shared/Contracts/Layout.lean`, `ProofF/Layout/Defs.lean`, `ProofF/Drop/
# DropGlueVecBusBlockDefs.lean`, `DropGlueLayoutDefs.lean`): `ColC`, `ProdC`, `AddScaledC`, `SpecExtendFormC`,
# `ConcatFormC`, `DropBBSpecT`, `DropLayoutSpecT`. The functional references are Python ports of the Model
# (`Rv64mc.Model.Layout`: `colRust`, `prodRust`, `addScaledRust` with `partitionPointRust`, `gpowRust` over
# `field.e_mul`). `MUT` names a deliberate mutation.
from llff import align_size
from contracts.common import Contract, MUT, STACKTOP, stop_exact
from contracts.field import e_mul

M64 = (1 << 64) - 1
GEN, ONE = (2, 0), (1, 0)


def e_pow(b, n):
    r = ONE
    while n:
        if n & 1:
            r = e_mul(*r, *b)
        b = e_mul(*b, *b)
        n >>= 1
    return r


def gpow(n):
    return e_pow(GEN, n & M64)


# ---- reading values (`Shared/Repr/Vec.lean`, `Layout.lean`) ----
class Bad(Exception):
    pass


def buf(cap, ptr, sz):
    return [(ptr, align_size(sz * cap))] if cap else []


def read_vec(e, a, sz, elem):
    """`VecAtH sz elem`: (values, blocks in `VecAtH`'s order: the buffer, then the elements')."""
    cap, ptr, ln = e.peek(a), e.peek(a + 8), e.peek(a + 16)
    if ln > cap or ptr + sz * cap >= 1 << 64:
        raise Bad('vec at %x: len %d cap %d' % (a, ln, cap))
    if ln > 1 << 20:
        raise Bad('vec at %x: len %d too large' % (a, ln))
    xs, bs = [], buf(cap, ptr, sz)
    for k in range(ln):
        x, b = elem(e, ptr + sz * k)
        xs.append(x)
        bs += b
    return xs, bs


def read_usizes(e, a):
    return read_vec(e, a, 8, lambda e, p: (e.peek(p), []))


def read_term(e, a):
    mono, bs = read_usizes(e, a)
    return (tuple(mono), (e.peek(a + 24), e.peek(a + 32))), bs


def read_form(e, a):
    ts, bs = read_vec(e, a, 40, read_term)
    return tuple(ts), bs


def read_forms(e, a):
    return read_vec(e, a, 24, read_form)


def read_slice(e, p, n):
    fs, bs = [], []
    for k in range(n):
        f, b = read_form(e, p + 24 * k)
        fs.append(f)
        bs += b
    return fs, bs


# ---- the Model's `Form` (`Model/Layout.lean`) ----
def partition_point(terms, mono):
    pred = lambda i: i < len(terms) and terms[i][0] < mono
    if not terms:
        return 0
    size, base = len(terms), 0
    while size > 1:
        half = size // 2
        if pred(base + half):
            base += half
        size -= half
    return base + (1 if pred(base) else 0)


def add_scaled(f, g, w):
    ts = list(f)
    for mono, c in g:
        c2 = e_mul(*w, *c)
        i = partition_point(ts, mono)
        if i < len(ts) and ts[i][0] == mono:
            m, c1 = ts[i]
            ts[i] = (m, (c1[0] ^ c2[0], c1[1] ^ c2[1]))
        else:
            ts.insert(i, (mono, c2))
    return tuple(ts)


def pz(x):
    """A peak or drift; mutation `l1-P-low` lowers it by 8 bytes, which the peak and drift checks must catch."""
    return x - 8 if 'l1-P-low' in MUT else x


def bufcost(sz, n):
    return align_size(sz * n) if n else 0


def mono_cost(g):
    return sum(bufcost(8, len(m)) for m, _ in g)


def grows_p(sz, c, n):
    t = 0
    while n > c:
        c = max(2 * c, 4)
        t += align_size(sz * c)
    return t


def cap_to(c, n):
    """`capTo`: the capacity `grow_one`'s chain reaches from `c` for `n` elements."""
    while n > c:
        c = max(2 * c, 4)
    return c


def clone_cost(f):
    return bufcost(40, len(f)) + mono_cost(f)


# ---- placement predicates ----
def live_blocks(c):
    return {(p, s) for p, (s, _) in c.cap.live.items()}


def hdr_h(c, live, own, a, n):
    """`HdrH live own sp a n`."""
    if a % 8:
        return False
    if c.sp <= a and a + n <= STACKTOP:
        return True
    return any(b not in own and b[0] <= a and a + n <= b[0] + b[1] for b in live)


def src_h(c, live, own, a, n):
    return n == 0 or hdr_h(c, live, own, a, n)


def apart(a, n, b):
    return a + n <= b[0] or b[0] + b[1] <= a


class FreshForm(Contract):
    shape = 'alloc'
    stops = True

    def stop(self, c, x, mem):
        """`HeapStop`: `a0 = 2` only without `Room` at the peak."""
        return stop_exact(c, x, self.P(c), False)

    def pre(self, c):
        if not hdr_h(c, live_blocks(c), [], c.regs[10], 24):
            return 'HdrH slot'
        return None

    def snap(self, c):
        return live_blocks(c)

    def want(self, c):
        raise NotImplementedError

    def post(self, c, r):
        try:
            f, bs = read_form(c.emu, c.regs[10])
        except Bad as x:
            return 'FormAtH: %s' % x
        w = self.want(c)
        if 'l1-col-off1' in MUT:
            w = ((tuple(x + 1 for x in w[0][0]), w[0][1]),)
        if f != w:
            return 'value %s, want %s' % (f, w)
        if any(b in c.data for b in bs) or len(set(bs)) != len(bs):
            return 'bufs not fresh'
        return None

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 24

    def bufs(self, c, r):
        return read_form(c.emu, c.regs[10])[1]


class ColC(FreshForm):
    name = 'ColC'
    modules = ('Verifier.Layout.Col',)

    def want(self, c):
        return (((c.regs[11],), gpow(c.regs[12])),)

    def P(self, c):
        return pz(align_size(8) + align_size(40))

    D = P


class ProdC(FreshForm):
    name = 'ProdC'
    modules = ('Verifier.Layout.Prod',)

    def want(self, c):
        a, b = c.regs[11], c.regs[12]
        return (((min(a, b), max(a, b)), gpow(c.regs[13])),)

    def P(self, c):
        return pz(align_size(16) + align_size(40))

    D = P


class AddScaledC(Contract):
    """`Form::add_scaled(self, other, weight)`, `AddScaledC`. Mutation `l1-as-weight` flips a bit of the weight."""
    name = 'AddScaledC'
    modules = ('Verifier.Layout.Form.AddScaled',)
    shape = 'alloc'
    stops = True

    def stop(self, c, x, mem):
        """`HeapStop`: `a0 = 2` only without `Room` at the peak."""
        return stop_exact(c, x, self.P(c), False)

    def pre(self, c):
        e, x = c.emu, c.regs
        live = live_blocks(c)
        try:
            f, own = read_form(e, x[10])
            g, gbs = read_form(e, x[11])
        except Bad as b:
            return 'FormAtH: %s' % b
        if len(set(own)) != len(own):
            return 'own not Nodup'
        if not hdr_h(c, live, own, x[10], 24) or not hdr_h(c, live, own, x[11], 24):
            return 'HdrH'
        if any(b not in live or b in own or not apart(x[10], 24, b) for b in gbs):
            return 'other blocks'
        if any(b not in live for b in own):
            return 'own not live'
        c.pre_data = (f, g, own, live, e.peek(x[10]))
        return None

    def snap(self, c):
        return c.pre_data

    def post(self, c, r):
        f, g, own, live, cap = c.data
        w = (c.regs[12], c.regs[13])
        if 'l1-as-weight' in MUT:
            w = (w[0], w[1] ^ 1)
        try:
            h, bs = read_form(c.emu, c.regs[10])
        except Bad as b:
            return 'FormAtH: %s' % b
        if h != add_scaled(f, g, w):
            return 'value differs'
        if any(b in live and b not in own for b in bs):
            return 'bufs not fresh or recycled'
        if c.emu.peek(c.regs[10]) != cap_to(cap, len(h)):
            return 'capacity is not capTo'
        return None

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 24

    def own(self, c):
        return c.data[2] if c.data else []

    def bufs(self, c, r):
        live = c.data[3]
        return [b for b in read_form(c.emu, c.regs[10])[1] if b not in live]

    def P(self, c):
        f, g, _, _, cap = c.data
        return pz(grows_p(40, cap, len(f) + len(g)) + mono_cost(g))

    D = P

    def site(self, c):
        return 'self %s other %s' % (c.region(c.regs[10], 24), c.region(c.regs[11], 24))


class SpecExtendFormC(Contract):
    """`Vec<Form>::spec_extend(self, begin, end)`, `SpecExtendFormC`."""
    name = 'SpecExtendFormC'
    modules = ('Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend',)
    shape = 'alloc'
    stops = True

    def stop(self, c, x, mem):
        """`HeapStop`: `a0 = 2` only without `Room` at the peak."""
        return stop_exact(c, x, self.P(c), False)

    def pre(self, c):
        e, x = c.emu, c.regs
        live = live_blocks(c)
        a, lo, hi = x[10], x[11], x[12]
        if hi < lo or (hi - lo) % 24:
            return 'slice bounds'
        n = (hi - lo) // 24
        try:
            fs, bs = read_forms(e, a)
            src, sbs = read_slice(e, lo, n)
        except Bad as b:
            return 'FormsAtH: %s' % b
        own = buf(e.peek(a), e.peek(a + 8), 24)
        ebs = bs[len(own):]
        if not hdr_h(c, live, own, a, 24):
            return 'HdrH'
        if not src_h(c, live, own, lo, 24 * n):
            return 'SrcH'
        if n and not (a + 24 <= lo or hi <= a):  # `src = [] ∨ …`
            return 'slice meets header'
        if any(b not in live or b in own or not apart(a, 24, b) for b in sbs):
            return 'source blocks'
        if any(b not in live or b in own or not apart(a, 24, b) for b in ebs):
            return 'element blocks'
        if any(b not in live for b in own):
            return 'own not live'
        c.pre_data = (fs, src, own, ebs, live, e.peek(a))
        return None

    def snap(self, c):
        return c.pre_data

    def post(self, c, r):
        fs, src, own, ebs, live, cap = c.data
        try:
            hs, bs = read_forms(c.emu, c.regs[10])
        except Bad as b:
            return 'FormsAtH: %s' % b
        want = list(fs) + list(src)
        if 'l1-se-drop' in MUT:
            want = want[:-1]
        if hs != want:
            return 'value differs'
        rest = list(bs)
        for b in ebs:
            if b not in rest:
                return 'old element block lost'
            rest.remove(b)
        if any(b in live and b not in own for b in rest):
            return 'bufs not fresh or recycled'
        k, ln = len(src), len(fs)
        if c.emu.peek(c.regs[10]) != (cap if k <= cap - ln else max(2 * cap, ln + k, 4)):
            return 'capacity is not specExtendCap'
        return None

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 24

    def own(self, c):
        return c.data[2] if c.data else []

    def bufs(self, c, r):
        live = c.data[4]
        return [b for b in read_forms(c.emu, c.regs[10])[1] if b not in live]

    def P(self, c):
        fs, src, _, _, _, cap = c.data
        k, ln = len(src), len(fs)
        res = 0 if k <= cap - ln else align_size(24 * max(2 * cap, ln + k, 4))
        return pz(res + sum(clone_cost(f) for f in src))

    D = P

    def site(self, c):
        return 'self %s src %s' % (c.region(c.regs[10], 24), c.region(c.regs[11], 24))


class ConcatFormC(Contract):
    """`[&[Form]]::concat` on three slices, `ConcatFormC`."""
    name = 'ConcatFormC'
    modules = ('Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat',)
    shape = 'alloc'
    stops = True

    def stop(self, c, x, mem):
        """`HeapStop`: `a0 = 2` only without `Room` at the peak."""
        return stop_exact(c, x, self.P(c), False)

    def pre(self, c):
        e, x = c.emu, c.regs
        live = live_blocks(c)
        if not hdr_h(c, live, [], x[10], 24) or not hdr_h(c, live, [], x[11], 48):
            return 'HdrH'
        ss = []
        for k in range(3):
            p, n = e.peek(x[11] + 16 * k), e.peek(x[11] + 16 * k + 8)
            if not src_h(c, live, [], p, 24 * n):
                return 'SrcH %d' % k
            try:
                s, sbs = read_slice(e, p, n)
            except Bad as b:
                return 'slice: %s' % b
            if any(b not in live for b in sbs):
                return 'slice blocks'
            ss.append(s)
        c.pre_data = (ss, live)
        return None

    def snap(self, c):
        return c.pre_data

    def post(self, c, r):
        ss, live = c.data
        try:
            hs, bs = read_forms(c.emu, c.regs[10])
        except Bad as b:
            return 'FormsAtH: %s' % b
        if hs != ss[0] + ss[1] + ss[2]:
            return 'value differs'
        if any(b in live for b in bs):
            return 'bufs not fresh'
        return None

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 24

    def bufs(self, c, r):
        return read_forms(c.emu, c.regs[10])[1]

    def P(self, c):
        fl = c.data[0][0] + c.data[0][1] + c.data[0][2]
        return pz(bufcost(24, len(fl)) + sum(clone_cost(f) for f in fl))

    D = P


# ---- drops: the blocks in the order they are freed (`DropGlueVecVecFormDefs.lean`'s `vecB`) ----
def hcap(e, a): return e.peek(a)
def hptr(e, a): return e.peek(a + 8)
def hlen(e, a): return e.peek(a + 16)


def vec_b(e, a, sz, f, ok=True):
    if ok and hlen(e, a) > hcap(e, a):
        raise Bad('len > cap at %x' % a)
    out = []
    for k in range(hlen(e, a)):
        out += f(e, hptr(e, a) + sz * k)
    return out + buf(hcap(e, a), hptr(e, a), sz)


def form_b(e, a):
    return vec_b(e, a, 40, lambda e, t: buf(hcap(e, t), hptr(e, t), 8))


def forms_b(e, a):
    return vec_b(e, a, 24, form_b)


def vv_b(e, a):
    return vec_b(e, a, 24, forms_b)


def bb_b(e, a):
    return vec_b(e, a, 48, forms_b)


def table_b(e, t):
    return buf(hcap(e, t), hptr(e, t), 16) + vv_b(e, t + 24) + vv_b(e, t + 48)


def layout_b(e, a):
    return (vec_b(e, a, 80, table_b) + bb_b(e, a + 24) + bb_b(e, a + 48) + bb_b(e, a + 72) +
            buf(hcap(e, a + 96), hptr(e, a + 96), 24) + buf(hcap(e, a + 120), hptr(e, a + 120), 8))


class DropBase(Contract):
    shape = 'consume'
    hdr = 24

    def pre(self, c):
        e, a = c.emu, c.regs[10]
        live = live_blocks(c)
        try:
            B = self.blocks(e, a)
        except Bad as b:
            return 'Ok: %s' % b
        if 'l1-drop-own' in MUT and B:
            B = B[1:]
        if len(set(B)) != len(B):
            return 'not Nodup'
        if any(b not in live for b in B):
            return 'a block not in use'
        if a % 8 or not ((c.sp <= a and a + self.hdr <= STACKTOP) or
                         any(b not in B and b[0] <= a and a + self.hdr <= b[0] + b[1] for b in live)):
            return 'HdrAt'
        c.pre_data = B
        return None

    def snap(self, c):
        return c.pre_data

    def own(self, c):
        return c.data or []

    def site(self, c):
        return 'hdr %s' % c.region(c.regs[10], self.hdr)


class DropBBSpecT(DropBase):
    name = 'DropBBSpecT'
    modules = ('Core.Ptr.DropGlueVecBusBlock',)
    blocks = staticmethod(bb_b)


class DropLayoutSpecT(DropBase):
    name = 'DropLayoutSpecT'
    modules = ('Core.Ptr.DropGlueLayout',)
    hdr = 192
    blocks = staticmethod(layout_b)


ALL = [ColC(), ProdC(), AddScaledC(), SpecExtendFormC(), ConcatFormC(), DropBBSpecT(), DropLayoutSpecT()]

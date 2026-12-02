# `keccak::open` (`ProofF/Keccak/Open/Defs.lean`'s `OpenC`) and its cut predicates (`Open/Cuts.lean`), wave K2.
# The contract: `Pre` (the result slot and the transcript writable, `depth <= 24`, the point long enough, the
# segments and slots in range, at most 1600 weights), the post (the row is `Model.openRow` of the two kernels, the
# slot's `Vec` fresh and `slotBits` long, the returned block the slot's buffer; `Err` with the niche and nothing
# allocated), `HeapStop` at `P`. Each cut predicate checks the frame, the registers and the row at its label against
# the Model's values. `MUT`: `k2open-row-off` (the reference row's first element perturbed), `k2open-cut-seg` (the
# segment cut expects one segment more). Standard library only.
from contracts.common import Contract, dst_ok, in_window, stop_exact, BOT, TOP, STACKTOP, MUT
from contracts.k2_pending import open_fail
from contracts.t2 import collect_p
from contracts.t2b import heap_pre, sumcheck_p
from contracts.field import e_mul
from llff import align_size

M64 = (1 << 64) - 1
BASE = 0x80023768
FRAME = 0x770
ALLOC = 0xa0002008
MASKS = {0x298: 0xff00, 0x2a0: 0x0f0f0f0f0f0f0f0f, 0x2a8: 0xff000000, 0x2b0: 0x3333333333333333,
         0x2b8: 0x5555555555555555, 0x2c0: 0x8888888888888888, 0x2c8: 0x4444444444444444,
         0x2d0: 0x1111111111111111, 0x180: 0x2222222222222222}
MK = [0x1111111111111111, 0x2222222222222222, 0x4444444444444444, 0x8888888888888888]


def L(n):
    return BASE + 4 * n


def rev(x):
    return int('{:064b}'.format(x)[::-1], 2)


def segments(depth):
    """`Model.KeccakShape.segments`."""
    n = 0
    for s in range(1, 25):
        if (s * depth) & M64 > 24:
            break
        n += 1
    return n


def log2_ceil(v):
    """`log2CeilRust`: `64 - clz(v.saturating_sub(1))`."""
    return (max(v, 1) - 1).bit_length()


def slot_bits(depth):
    return log2_ceil(25 * segments(depth))


def e_add(a, b):
    return (a[0] ^ b[0], a[1] ^ b[1])


def eq_kernel(point):
    """`Model.eqKernelRust`."""
    out = [(0, 0)] * (1 << (len(point) % 64))
    out[0] = (1, 0)
    for k, r in enumerate(point):
        h = 1 << k
        for j in range(h):
            v = out[j]
            hh = e_mul(r[0], r[1], v[0], v[1])
            out[j + h] = hh
            out[j] = e_add(v, hh)
    return out


def inner(row, sc, chunk, upto=None):
    row = list(row)
    for z in range(min(64, len(chunk)) if upto is None else upto):
        p = e_mul(sc[0], sc[1], chunk[z][0], chunk[z][1])
        row[z] = e_add(row[z], p)
    return row


def chunks(w):
    return [w[64 * i:64 * i + 64] for i in range((len(w) + 63) // 64)]


def open_row(S, T, W, first, count, lanes=None, z=None):
    """`Model.openRow`, its prefix of `count` segments, then `lanes` lanes of segment `count` and `z` positions of
    the next lane."""
    row = [(0, 0)] * 64
    ch = chunks(W)
    get = lambda l, i: l[i] if i < len(l) else (0, 0)
    for seg in range(count):
        for lane, c in enumerate(ch):
            a, b = get(S, seg), get(T, 25 * (first + seg) + lane)
            row = inner(row, e_mul(a[0], a[1], b[0], b[1]), c)
    if lanes is not None:
        seg = count
        for lane in range(lanes):
            a, b = get(S, seg), get(T, 25 * (first + seg) + lane)
            row = inner(row, e_mul(a[0], a[1], b[0], b[1]), ch[lane])
        if z is not None:
            a, b = get(S, seg), get(T, 25 * (first + seg) + lanes)
            row = inner(row, e_mul(a[0], a[1], b[0], b[1]), ch[lanes], z)
    return row


def vec(em, p, n):
    return [(em.peek(p + 16 * i), em.peek(p + 16 * i + 8)) for i in range(n)]


def claim(em, c):
    """The claim at `c`: its `point` and `weights` (`Layouts.KeccakClaim`, `Vec` = cap, ptr, len)."""
    return vec(em, em.peek(c + 0x20), em.peek(c + 0x28)), vec(em, em.peek(c + 0x38), em.peek(c + 0x40))


def args(regs, em):
    point, w = claim(em, regs[14])
    return dict(t=regs[11], ls=regs[12], depth=regs[13], c=regs[14], first=regs[15], count=regs[16],
                point=point, w=w)


def hdr_at(live, sp, a, n):
    """`HdrAtN live [] sp a n`: 8-aligned, on the caller's stack or inside a block in use."""
    if a % 8:
        return False
    return (sp <= a and a + n <= STACKTOP) or any(b <= a and a + n <= b + z for b, (z, *_r) in live.items())


def claim_blocks(em, c):
    """The claim's three buffers' blocks (`mu`, `point`, `weights`), `(ptr, alignSize (16 cap))` where `cap > 0`."""
    out = []
    for o in (0x0, 0x18, 0x30):
        cap, ptr = em.peek(c + o), em.peek(c + o + 8)
        if cap:
            out.append((ptr, align_size(16 * cap)))
    return out


def pre_fail(a, sp, res, em=None, live=None):
    if em is not None:
        c, t = a['c'], a['t']
        if not (sp <= res and res + 1064 <= STACKTOP):
            return 'result slot not on the caller stack'
        if live is not None and not hdr_at(live, sp, c, 88):
            return 'claim header'
        for p_, z in claim_blocks(em, c):
            if not (t + 360 <= p_ or p_ + z <= t):
                return 'a claim block meets the transcript'
        for o, n in ((0x18, len(a['point'])), (0x30, len(a['w']))):
            ptr = em.peek(c + o + 8)
            if ptr % 8 or (n and not in_window(ptr, 16 * n)):
                return 'claim buffer at %x' % o
    ls, depth, first, count = a['ls'], a['depth'], a['first'], a['count']
    if res % 8 or not dst_ok(sp, res, 1064):
        return 'result slot'
    if a['t'] % 8 or not dst_ok(sp, a['t'], 360):
        return 'transcript'
    if depth > 24:
        return 'depth > 24'
    if ls < 4 or ls - 4 > len(a['point']):
        return 'point shorter than pack_bits'
    if len(a['point']) - (ls - 4) >= 59:
        return 'point tail of 59 coordinates or more'
    if count > 1 << (len(a['point']) - (ls - 4)):
        return 'count past the segments kernel'
    if 25 * (first + count) > 1 << slot_bits(depth):
        return 'slot index past the slots kernel'
    if len(a['w']) > 1600:
        return 'more than 1600 weights'
    return None


def ek_d(n):
    return align_size(16 * (1 << n))


def ek_p(n):
    """`Pending.ekP`: the table, and a `Scaled` table from the round of 256 multiplications on."""
    return ek_d(n) + (align_size(16 * (22 << 6)) if n >= 9 else 0)


def sc_p(count, n):
    """`Pending.scP`: T's `sumcheckP`."""
    return sumcheck_p(count, n)


def p_open(a):
    """`openP` (`Open/Defs.lean`): the equalities, `sumcheck`'s peak (the slot's buffer in it), the two kernels'
    peaks; each phase's live blocks are a sub-sum."""
    sb = slot_bits(a['depth'])
    k = len(a['point']) - (a['ls'] - 4)
    return align_size(24 * sb) + sc_p(3, sb) + ek_p(k) + ek_p(sb)


class OpenC(Contract):
    name = 'OpenC'
    modules = ('Verifier.Keccak.Open',)
    shape = 'alloc'
    stops = True

    def pre(self, c):
        a = args(c.regs, c.emu)
        tr = c.regs[11]
        f = heap_pre(c, tr, c.regs[10], 1064)
        if f:
            return 'TranscSlotPre: ' + f
        return pre_fail(a, c.sp, c.regs[10])

    def snap(self, c):
        a = args(c.regs, c.emu)
        a['proof'] = c.emu.peek(c.regs[11] + 328)
        a['fail'] = open_fail(c, c.regs[11], slot_bits(a['depth']), (c.regs[17], c.regs[28]))
        return a

    def post(self, c, r):
        em, res, a = c.emu, c.regs[10], c.data
        if em.peek(res) == M64:
            return None
        if em.peek(c.regs[11] + 328) != a['proof']:
            return 'the transcript proof pointer moved'
        cap, ptr, ln = em.peek(res), em.peek(res + 8), em.peek(res + 16)
        sb = slot_bits(a['depth'])
        if ln != sb or cap < ln:
            return 'slot length %d, want %d' % (ln, sb)
        slot = vec(em, ptr, ln)
        pb = a['ls'] - 4
        S, T = eq_kernel(a['point'][pb:]), eq_kernel(slot)
        want = open_row(S, T, a['w'], a['first'], a['count'])
        if 'k2open-row-off' in MUT:
            want[0] = (want[0][0] ^ 1, want[0][1])
        got = vec(em, res + 0x18, 64)
        if got != want:
            k = next(i for i in range(64) if got[i] != want[i])
            return 'row element %d differs' % k
        return None

    def stop(self, c, x, mem):
        return stop_exact(c, x, self.P(c), bool(c.data and c.data.get('fail')))

    def bufs(self, c, r):
        em, res = c.emu, c.regs[10]
        if em.peek(res) == M64:
            return []
        cap, ptr = em.peek(res), em.peek(res + 8)
        return [(ptr, align_size(16 * cap))] if cap else []

    def out(self, c, a):
        res, t = c.regs[10], c.regs[11]
        return res <= a < res + 1064 or t <= a < t + 360

    def P(self, c):
        return p_open(c.data) if c.data else 0

    def D(self, c):
        sb = slot_bits(c.data['depth']) if c.data else 0
        return align_size(24 * sb) + align_size(16 * sb) if c.data else 0

    def site(self, c):
        return 'res %s; t %s; claim %s; depth %d first %d count %d' % (
            c.region(c.regs[10], 1064), c.region(c.regs[11], 360), c.region(c.regs[14], 88), c.regs[13],
            c.regs[15], c.regs[16])


# ---- cut predicates ----
def frame_base(cap, f):
    """`Fr` (`Open/Cuts.lean`): the frame's `sp`, the saved registers, the result, `first`, `count`."""
    x, sp, R = cap.x, cap.x[2], f.regs
    if sp != f.sp - FRAME:
        return 'sp'
    saved = [(0x768, 1), (0x760, 8), (0x758, 9)] + [(0x750 - 8 * k, 18 + k) for k in range(10)]
    for o, r in saved:
        if cap.peek(sp + o) != R[r]:
            return 'saved x%d at %x' % (r, o)
    return None


def after_args(cap, f):
    x, sp, R = cap.x, cap.x[2], f.regs
    if cap.peek(sp + 0x30) != R[10] or cap.peek(sp + 0x78) != R[15] or cap.peek(sp + 0x80) != R[16]:
        return 'result, first or count'
    return None


def regs_kept(cap, f):
    """`x20 .. x24` the value's limbs, the claim, `log_steps`, the transcript."""
    x, R = cap.x, f.regs
    if (x[20], x[21], x[22], x[23], x[24]) != (R[28], R[17], R[14], R[12], R[11]):
        return 'x20..x24'
    return None


_PA = {}


def proof_kept(cap, f):
    """`Tr0`'s and `Mid`'s `proofAddrH M a1 = proofAddrH m a1`: the transcript's proof pointer as at the first cut of
    the call."""
    key = (id(cap), f.seq0, f.sp)
    v = cap.peek(f.regs[11] + 328)
    if len(_PA) > 256:
        _PA.clear()
    return None if _PA.setdefault(key, v) == v else 'the transcript proof pointer moved'


def w_at(cap, f, sp, w):
    """`WAt`: the weights at `0x70`, in the heap, 8-aligned."""
    p_ = cap.peek(sp + 0x70)
    if p_ % 8 or not (BOT <= p_ and p_ + 16 * len(w) <= TOP) or vec(cap, p_, len(w)) != w:
        return 'weights at 0x70'
    return None


def cut_fill(cap):
    """`FillAt k` at label 65: the equalities' buffer from `x27`, `k` tags zero, `x10` at tag `k`."""
    f = cap.stack[-1]
    r = frame_base(cap, f) or after_args(cap, f) or regs_kept(cap, f) or proof_kept(cap, f)
    if r:
        return r
    x, R = cap.x, f.regs
    sb = slot_bits(R[13])
    if x[26] != sb or x[25] != 24 * sb or x[8] != ALLOC or cap.peek(x[2] + 0x38) != ALLOC:
        return 'slot_bits %d (x26 %d)' % (sb, x[26])
    ptr = x[27]
    if ptr not in cap.live or cap.live[ptr][0] != align_size(24 * sb):
        return 'equalities block'
    k, rem = divmod(x[10] - ptr, 24)
    if rem or not 0 <= k < sb or x[11] != ptr + 24 * (sb - 1):
        return 'cursor'
    if any(cap.peek(ptr + 24 * j) != 0 for j in range(k)):
        return 'tags'
    return None


def cut_sumcheck(cap):
    """`SumAt` at label 69: every tag zero (`List.replicate slotBits none`)."""
    f = cap.stack[-1]
    r = frame_base(cap, f) or after_args(cap, f) or regs_kept(cap, f) or proof_kept(cap, f)
    if r:
        return r
    x, R = cap.x, f.regs
    sb = slot_bits(R[13])
    ptr = x[27]
    if x[26] != sb or x[25] != 24 * sb or ptr not in cap.live:
        return 'slot_bits'
    if any(cap.peek(ptr + 24 * j) != 0 for j in range(sb)):
        return 'tags'
    return None


_K = {}


def kernels(cap, f, sp):
    """The two kernels as `Model.eqKernelRust` of the point's tail and of the slot (cached per call)."""
    key = (id(cap), f.seq0, f.sp)
    if key in _K:
        return _K[key]
    if len(_K) > 64:
        _K.clear()
    R = f.regs
    point, w = claim(cap, R[14])
    pb = R[12] - 4
    S, T = eq_kernel(point[pb:]), eq_kernel(vec(cap, cap.peek(sp + 0x20), cap.peek(sp + 0x28)))
    _K[key] = (S, T, w)
    return S, T, w


_N = {}


def sample(cap, name):
    """Check every visit of the first two calls, and one in 61 after: the row's reference is a fold of the whole
    prefix."""
    f = cap.stack[-1]
    k = (id(cap), name, f.seq0, f.sp)
    _N[k] = _N.get(k, 0) + 1
    if len(_N) > 4096:
        _N.clear()
    return _N[k] <= 3 or _N[k] % 61 == 0


def cut_loops(cap):
    """`LoopsAt` at label 123: the slot's `Vec`, the value, the two kernels' headers and contents, the row zero, the
    equalities freed; `x22` the claim; the transcript's proof where it was."""
    f = cap.stack[-1]
    r = frame_base(cap, f) or after_args(cap, f) or proof_kept(cap, f)
    if r is None and cap.x[22] != f.regs[14]:
        r = 'x22 not the claim'
    if r:
        return r
    sp, R = cap.x[2], f.regs
    sb = slot_bits(R[13])
    if cap.peek(sp + 0x28) != sb:
        return 'slot length'
    S, T, w = kernels(cap, f, sp)
    if vec(cap, cap.peek(sp + 0x2e0), cap.peek(sp + 0x2e8)) != S or cap.peek(sp + 0x2e8) != len(S):
        return 'segments kernel'
    if vec(cap, cap.peek(sp + 0x6f8), cap.peek(sp + 0x700)) != T or cap.peek(sp + 0x700) != len(T):
        return 'slots kernel'
    if any(cap.peek(sp + 0x2f0 + 8 * k) for k in range(128)):
        return 'row not zero'
    return None


def headers(cap, f, sp, w):
    """`Hd`: the kernels' and the weights' cursors kept in the frame from label 147 on."""
    if cap.peek(sp + 0x58) != cap.peek(sp + 0x2e0) or cap.peek(sp + 0x68) != cap.peek(sp + 0x2e8):
        return 'segments header'
    if cap.peek(sp + 0x98) != cap.peek(sp + 0x6f8) or cap.peek(sp + 0xa0) != cap.peek(sp + 0x700):
        return 'slots header'
    wp = cap.peek(f.regs[14] + 0x38)
    first = min(len(w), 64)
    if (cap.peek(sp + 0x70), cap.peek(sp + 0x60), cap.peek(sp + 0x48), cap.peek(sp + 0x50)) != \
            (wp, first, wp + 16 * first, len(w) - first):
        return 'weights cursor'
    for o, v in MASKS.items():
        if cap.peek(sp + o) != v:
            return 'mask at %x' % o
    return None


def cut_seg(cap):
    """`SegAt seg` at label 201: `seg < count` in `x12`, the row `openRow … first seg`."""
    if not sample(cap, 'cut_seg'):
        return None
    f = cap.stack[-1]
    r = frame_base(cap, f) or after_args(cap, f)
    if r:
        return r
    x, sp, R = cap.x, cap.x[2], f.regs
    S, T, w = kernels(cap, f, sp)
    r = headers(cap, f, sp, w) or w_at(cap, f, sp, w) or proof_kept(cap, f)
    if r:
        return r
    seg = x[12]
    if 'k2open-cut-seg' in MUT:
        seg += 1
    if not seg < R[16] or not w:
        return 'segment %d of %d' % (seg, R[16])
    if vec(cap, sp + 0x2f0, 64) != open_row(S, T, w, R[15], seg):
        return 'row at segment %d' % seg
    return None


def seg_pieces(cap, sp, a):
    """The segment weight's 24 pieces at `0xa8 .. 0x160`: each limb's (and their sum's) masks and reversed masks."""
    want = []
    for v in (a[0], a[1], a[0] ^ a[1]):
        want += [v & MK[k] for k in range(4)] + [rev(v) & MK[k] for k in range(4)]
    offs = [0x160, 0x158, 0x150, 0x148, 0x140, 0x138, 0x130, 0x128,
            0x120, 0x118, 0x110, 0x108, 0x100, 0xf8, 0xf0, 0xe8,
            0xe0, 0xd8, 0xd0, 0xc8, 0xc0, 0xb8, 0xb0, 0xa8]
    return None if [cap.peek(sp + o) for o in offs] == want else 'segment pieces'


def cut_lane(cap):
    """`LaneAt seg lane` at label 398: `x13` the slot index, `x6`, `x14`, `x15`, `x11` this chunk and what is left,
    `x12 = lane + 1`, the segment's pieces, the row through `lane` lanes."""
    if not sample(cap, 'cut_lane'):
        return None
    f = cap.stack[-1]
    r = frame_base(cap, f) or after_args(cap, f)
    if r:
        return r
    x, sp, R = cap.x, cap.x[2], f.regs
    S, T, w = kernels(cap, f, sp)
    r = headers(cap, f, sp, w) or w_at(cap, f, sp, w) or proof_kept(cap, f)
    if r:
        return r
    seg, lane = cap.peek(sp + 0x88) - 1, x[12] - 1
    first = R[15]
    wp = cap.peek(sp + 0x70)
    if cap.peek(sp + 0x90) != 25 * (first + seg) or x[13] != 25 * (first + seg) + lane:
        return 'slot index'
    n = min(64, len(w) - 64 * lane)
    if (x[6], x[14], x[15], x[11]) != (wp + 1024 * lane, n, wp + 1024 * lane + 16 * n, len(w) - 64 * lane - n):
        return 'chunk cursor'
    r = seg_pieces(cap, sp, S[seg])
    if r:
        return r
    if vec(cap, sp + 0x2f0, 64) != open_row(S, T, w, first, seg, lane):
        return 'row at lane %d' % lane
    return None


def scale_pieces(cap, sp, sc):
    want = []
    for v in (sc[0], sc[1], sc[0] ^ sc[1]):
        want += [v & MK[k] for k in range(4)] + [rev(v) & MK[k] for k in range(4)]
    offs = [0x248, 0x240, 0x238, 0x230, 0x228, 0x220, 0x218, 0x210,
            0x208, 0x200, 0x1f8, 0x1f0, 0x1e8, 0x1e0, 0x1d8, 0x1d0,
            0x1c8, 0x1c0, 0x1b8, 0x1b0, 0x1a8, 0x1a0, 0x198, 0x190]
    return None if [cap.peek(sp + o) for o in offs] == want else 'scale pieces'


def cut_inner(cap):
    """`InnerAt seg lane z` at label 1188: the scale's 24 pieces, `x13` the row cursor `sp + 0x2f8 + 16 z`, `x12`
    the weight cursor (8 past the weight), the row through `z` positions."""
    if not sample(cap, 'cut_inner'):
        return None
    f = cap.stack[-1]
    r = frame_base(cap, f) or after_args(cap, f)
    if r:
        return r
    x, sp, R = cap.x, cap.x[2], f.regs
    S, T, w = kernels(cap, f, sp)
    r = w_at(cap, f, sp, w) or proof_kept(cap, f)
    if r:
        return r
    seg, lane = cap.peek(sp + 0x88) - 1, cap.peek(sp + 0x170) - 1
    first = R[15]
    z, rem = divmod(x[13] - (sp + 0x2f8), 16)
    wp = cap.peek(sp + 0x70)
    n = min(64, len(w) - 64 * lane)
    if rem or not 0 <= z < n or x[12] != wp + 1024 * lane + 16 * z + 8:
        return 'cursors z %d' % z
    a, b = S[seg], T[25 * (first + seg) + lane]
    r = scale_pieces(cap, sp, e_mul(a[0], a[1], b[0], b[1]))
    if r:
        return r
    if vec(cap, sp + 0x2f0, 64) != open_row(S, T, w, first, seg, lane, z):
        return 'row at z %d' % z
    return None


def cut_latch(cap):
    """`ChunkDone seg lane` at label 1802: the row through lane `lane`."""
    if not sample(cap, 'cut_latch'):
        return None
    f = cap.stack[-1]
    r = frame_base(cap, f) or after_args(cap, f)
    if r:
        return r
    sp, R = cap.x[2], f.regs
    S, T, w = kernels(cap, f, sp)
    r = w_at(cap, f, sp, w) or proof_kept(cap, f)
    if r:
        return r
    seg, lane = cap.peek(sp + 0x88) - 1, cap.peek(sp + 0x170) - 1
    if vec(cap, sp + 0x2f0, 64) != open_row(S, T, w, R[15], seg, lane + 1):
        return 'row after lane %d' % lane
    return None


def cut_ok(cap):
    """`OkAt` at label 1811: the row `openRow … first count` (or zero where `count = 0` or no weights)."""
    f = cap.stack[-1]
    r = frame_base(cap, f) or after_args(cap, f)
    if r:
        return r
    sp, R = cap.x[2], f.regs
    S, T, w = kernels(cap, f, sp)
    if vec(cap, sp + 0x2f0, 64) != open_row(S, T, w, R[15], R[16]):
        return 'row at the end'
    return None


def cut_err(cap):
    """`ErrAt` at label 1851: `sumcheck`'s `Err` (the niche) in the frame, the equalities still to free."""
    f = cap.stack[-1]
    r = frame_base(cap, f) or after_args(cap, f)
    if r:
        return r
    sp = cap.x[2]
    if cap.peek(sp + 0x2f0) != M64 or cap.x[27] not in cap.live:
        return 'Err'
    return None


CUTS = {'open-fill': ('Verifier.Keccak.Open', L(65), cut_fill),
        'open-sumcheck': ('Verifier.Keccak.Open', L(69), cut_sumcheck),
        'open-loops': ('Verifier.Keccak.Open', L(123), cut_loops),
        'open-seg': ('Verifier.Keccak.Open', L(201), cut_seg),
        'open-lane': ('Verifier.Keccak.Open', L(398), cut_lane),
        'open-inner': ('Verifier.Keccak.Open', L(1188), cut_inner),
        'open-latch': ('Verifier.Keccak.Open', L(1802), cut_latch),
        'open-ok': ('Verifier.Keccak.Open', L(1811), cut_ok),
        'open-err': ('Verifier.Keccak.Open', L(1851), cut_err)}

CONTRACTS = {'k2open': [OpenC()]}

# Wave K2's drafts of the transcript and multilinear callees (`ProofF/Keccak/Pending.lean`): `TranscriptAtH`'s
# structural half and `TrLiveH` (`tr_pre`), `SampleC`, `GrindCheckC`, `NextScalarsC`, `SumcheckC`, `EqKernelC`.
# A Python mirror of the sponge (`Sponge::duplex`, `absorb`, `sample`, `absorb_nonce`) checks the values and the
# next transcript of `sample`, `grind_check` and `next_scalars`; `sumcheck` is checked for its result's shape, the
# slot's tag, the point's length and the transcript's structure after it; `eq_kernel` against a Python
# `eq_kernel` over `E`. `MUT` names a deliberate mutation: `k2-sample-swap`, `k2-grind-off`, `k2-ns-off1`,
# `k2-sc-len`, `k2-ek-one`.
from contracts.common import Contract, read_ok, dst_ok, apart, stop_exact, BOT, TOP, ALLOC, ALLOC_SIZE, MUT
from contracts.field import e_mul
from llff import align_size
import bcmodel

M64 = (1 << 64) - 1
NICHE = M64                     # `Result<(), _>`'s `Ok`, `Result<Vec<..>, _>`'s `Err`
DS_OBSERVE, DS_POW_NONCE = 1, 4
TR, PROOF, SPONGE = 360, 48, 328
OFF_PROOF, OFF_SO, OFF_OO, OFF_CK = 328, 336, 344, 352


# ---- the transcript in memory ----
def vec(e, a):
    return e.peek(a), e.peek(a + 8), e.peek(a + 16)          # cap, ptr, len


def vec_blocks(e, a, sz, elem=None):
    """The blocks a `Vec` at `a` owns: its buffer (when `cap != 0`), then each element's (`elem(addr)`)."""
    cap, ptr, ln = vec(e, a)
    if ln > cap or ln > 1 << 24:
        raise ValueError('vec %x len %d cap %d' % (a, ln, cap))
    out = [(ptr, align_size(sz * cap))] if cap else []
    if elem:
        for k in range(ln):
            out += elem(ptr + sz * k)
    return out


def tr_blocks(e, a):
    """`TranscriptAtBH`'s `bs`: the stream's buffer, then the openings' (`Vec<Vec<MerklePath>>`)."""
    q = e.peek(a + OFF_PROOF)
    path = lambda p: vec_blocks(e, p, 8) + vec_blocks(e, p + 24, 32)
    phase = lambda p: vec_blocks(e, p, 56, path)
    return vec_blocks(e, q, 16) + vec_blocks(e, q + 24, 24, phase)


def sponge(e, s):
    tag = e.peek(s)
    ground = (e.peek(s + 8), e.peek(s + 16)) if tag == 1 else None
    st = [e.peek(s + 24 + 8 * k) for k in range(25)]
    n = e.peek(s + 320)
    pend = [(e.peek(s + 224 + 24 * k), e.peek(s + 232 + 24 * k), e.peek(s + 240 + 24 * k)) for k in range(min(n, 4))]
    return {'st': st, 'pend': pend, 'ground': ground, 'tag': tag}


def tr_state(e, a):
    q = e.peek(a + OFF_PROOF)
    cap, ptr, ln = vec(e, q)
    return {'sp': sponge(e, a), 'so': e.peek(a + OFF_SO), 'oo': e.peek(a + OFF_OO), 'ck': e.peek(a + OFF_CK) & 0xff,
            'q': q, 'stream': (ptr, ln)}


def tr_pre(c, a, heap):
    """`TrArg` (`TranscriptAtH`'s structure, `DstOk`, the proof `ReadOk`) and, for a heap callee, `TrLiveH`."""
    e, sp = c.emu, c.sp
    if a % 8 or not dst_ok(sp, a, TR):
        return 'transcript not writable'
    q = e.peek(a + OFF_PROOF)
    if q % 8 or not read_ok(sp, q, PROOF) or not apart(q, PROOF, a, TR):
        return 'proof'
    s = sponge(e, a)
    if s['tag'] not in (0, 1) or e.peek(a + 320) > 4:
        return 'sponge'
    if e.peek(a + OFF_CK) & 0xff not in (0, 1):
        return 'checked'
    try:
        bs = tr_blocks(e, a)
    except ValueError as x:
        return str(x)
    cap, ptr, ln = vec(e, q)
    if e.peek(a + OFF_SO) > ln or e.peek(a + OFF_OO) > vec(e, q + 24)[2]:
        return 'offsets'
    live = c.cap.live
    for p, z in bs:
        if p % 8 or not (BOT <= p and p + z <= TOP) or not apart(p, z, a, TR) or not apart(p, z, q, PROOF):
            return 'block %x apart' % p
        if heap and (p not in live or live[p][0] < z):
            return 'block %x not in use' % p
    if heap:
        for x, n in ((a, TR), (q, PROOF)):
            if not home_ok(c, x, n):
                return 'TrHomeH %x' % x
    return None


def off_free(c, x, n):
    """`OffFreeH env live sp x n`: `home_ok`, or 8-aligned and wholly outside the heap."""
    return home_ok(c, x, n) or (x % 8 == 0 and (x + n <= BOT or TOP <= x) and
                                not (x < ALLOC + ALLOC_SIZE and ALLOC < x + n))


def home_ok(c, x, n):
    """`HdrAtN live [] sp x n`: 8-aligned, on the caller's stack or inside a block in use."""
    if x % 8:
        return False
    if c.sp <= x and x + n <= 0xc0000000:
        return True
    return any(p <= x and x + n <= p + z for p, (z, _) in c.cap.live.items())


# ---- the sponge's mirror ----
def duplex(s):
    inp = s['st'][:]
    for k in range(16):
        inp[k] = 0
    for i, (c0, c1, tag) in enumerate(s['pend']):
        inp[4 * i:4 * i + 4] = [c0, c1, 0, tag]
    s['st'] = bcmodel.keccak_f(inp)
    s['pend'] = []


def absorb(s, v, tag):
    if len(s['pend']) == 4:
        duplex(s)
    s['pend'].append((v[0], v[1], tag))


def sample(s):
    if s['ground'] is not None:
        g, s['ground'] = s['ground'], None
        return g
    duplex(s)
    return (s['st'][0], s['st'][1])


def placed(c, a, heap):
    """The chaining facts of the posts: the proof's address kept, and for a heap callee `TrHomeH` after it."""
    q = c.emu.peek(a + OFF_PROOF)
    if q != c.data['q']:
        return 'proof address changed'
    if heap and not (home_ok(c, a, TR) and home_ok(c, q, PROOF)):
        return 'TrHomeH after'
    return None


def same_sponge(e, a, s):
    got = sponge(e, a)
    if got['st'] != s['st'] or got['pend'] != s['pend'] or got['ground'] != s['ground']:
        return 'sponge differs'
    return None


def stream(e, t, k):
    ptr, _ = t['stream']
    return (e.peek(ptr + 16 * k), e.peek(ptr + 16 * k + 8))


def copy_sp(s):
    return {'st': s['st'][:], 'pend': s['pend'][:], 'ground': s['ground'], 'tag': s['tag']}


def grinding_bits(num):
    log = 0 if num <= 1 else (num - 1).bit_length()
    return max(0, log - 3)


class SampleC(Contract):
    name = 'SampleC'
    modules = ('Verifier.Transcript.Transcript.Sample',)

    def pre(self, c):
        return tr_pre(c, c.regs[10], False)

    def snap(self, c):
        return tr_state(c.emu, c.regs[10])

    def post(self, c, r):
        f = placed(c, c.regs[10], False)
        if f:
            return f
        s = copy_sp(c.data['sp'])
        v = sample(s)
        if 'k2-sample-swap' in MUT:
            v = (v[1], v[0])
        if (r[10], r[11]) != v:
            return 'value'
        return same_sponge(c.emu, c.regs[10], s)

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + SPONGE


def tr_out(a, w):
    return a <= w < a + OFF_PROOF or w in (a + OFF_SO, a + OFF_OO)


class GrindCheckC(Contract):
    name = 'GrindCheckC'
    modules = ('Verifier.Transcript.Transcript.GrindCheck',)

    def pre(self, c):
        if c.regs[11] >= 1 << 32:
            return 'bits'
        return tr_pre(c, c.regs[10], False)

    def snap(self, c):
        return tr_state(c.emu, c.regs[10])

    def post(self, c, r):
        e, a, bits, t = c.emu, c.regs[10], c.regs[11], c.data
        f = placed(c, a, False)
        if f:
            return f
        s = copy_sp(t['sp'])
        ok, so = True, t['so']
        if bits:
            if so >= t['stream'][1]:
                ok = False
            else:
                absorb(s, stream(e, t, so), DS_POW_NONCE)
                duplex(s)
                s['ground'] = (s['st'][0], s['st'][1])
                so += 1
                mask = M64 if bits >= 64 else (1 << bits) - 1
                if t['ck'] and s['st'][2] & mask:
                    ok = False
        if ok != (r[10] == NICHE):
            return 'Ok %s, a0 %x' % (ok, r[10])
        if ok:
            if e.peek(a + OFF_SO) != so + (1 if 'k2-grind-off' in MUT and bits else 0):
                return 'stream offset'
            return same_sponge(e, a, s)
        return None

    def out(self, c, a):
        return tr_out(c.regs[10], a)


def ns_d(n):
    return align_size(16 * (4 * n + 8))


class NextScalarsC(Contract):
    name = 'NextScalarsC'
    modules = ('Verifier.Transcript.Transcript.NextScalars',)
    shape = 'alloc'
    stops = True

    def pre(self, c):
        s, a = c.regs[10], c.regs[11]
        if s % 8 or not dst_ok(c.sp, s, 24) or not apart(s, 24, a, TR):
            return 'slot'
        if not off_free(c, s, 24):
            return 'OffFreeH slot'
        return tr_pre(c, a, True)

    def snap(self, c):
        return tr_state(c.emu, c.regs[11])

    def ok(self, c):
        t, n = c.data, c.regs[12]
        return t['so'] + n <= t['stream'][1]

    def post(self, c, r):
        e, slot, a, n, t = c.emu, c.regs[10], c.regs[11], c.regs[12], c.data
        f = placed(c, a, True)
        if f:
            return f
        if not self.ok(c):
            return None if e.peek(slot) == NICHE else 'Err tag'
        cap, ptr, ln = vec(e, slot)
        if cap == NICHE:
            return 'Ok tag'
        s = copy_sp(t['sp'])
        want = []
        for k in range(n):
            v = stream(e, t, t['so'] + k)
            want.append(v)
            absorb(s, v, 1)
        if 'k2-ns-off1' in MUT:
            want = want[1:] + want[:1]
        got = [(e.peek(ptr + 16 * k), e.peek(ptr + 16 * k + 8)) for k in range(ln)]
        if ln > cap or got != want:
            return 'scalars'
        if e.peek(a + OFF_SO) != t['so'] + n:
            return 'stream offset'
        return same_sponge(e, a, s)

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 24 or tr_out(c.regs[11], a)

    def bufs(self, c, r):
        e = c.emu
        if e.peek(c.regs[10]) == NICHE:
            return []
        cap, ptr, _ = vec(e, c.regs[10])
        return [(ptr, align_size(16 * cap))] if cap else []

    def D(self, c):
        return ns_d(c.regs[12])

    def P(self, c):
        return ns_d(c.regs[12])

    def stop(self, c, x, mem):
        return stop_exact(c, x, self.P(c), False)


def sc_p(count, n):
    return align_size(16 * n) + ns_d(count) + 3 * align_size(16 * (count + 1))


class SumcheckC(Contract):
    name = 'SumcheckC'
    modules = ('Verifier.Transcript.Sumcheck',)
    shape = 'alloc'
    stops = True

    def pre(self, c):
        x, e = c.regs, c.emu
        s, a, cnt, p, n = x[10], x[11], x[14], x[15], x[16]
        if s % 8 or not dst_ok(c.sp, s, 40) or not apart(s, 40, a, TR):
            return 'slot'
        if not off_free(c, s, 40):
            return 'OffFreeH slot'
        if n and not off_free(c, p, 24 * n):
            return 'OffFreeH equalities'
        if not 2 <= cnt < 1 << 32:
            return 'count'
        if n and (p % 8 or not read_ok(c.sp, p, 24 * n)):
            return 'equalities'
        for k in range(min(n, 1 << 16)):
            if e.peek(p + 24 * k) not in (0, 1):
                return 'equality tag'
        return tr_pre(c, a, True)

    def snap(self, c):
        return tr_state(c.emu, c.regs[11])

    def post(self, c, r):
        e, slot, a, n = c.emu, c.regs[10], c.regs[11], c.regs[16]
        f = placed(c, a, True)
        if f:
            return f
        if e.peek(slot) == NICHE:
            return None
        cap, ptr, ln = vec(e, slot)
        if ln != n + (1 if 'k2-sc-len' in MUT else 0) or ln > cap:
            return 'point length %d of %d' % (ln, n)
        return tr_pre(c, a, False) and 'transcript after: ' + tr_pre(c, a, False)

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 40 or tr_out(c.regs[11], a)

    def bufs(self, c, r):
        e = c.emu
        if e.peek(c.regs[10]) == NICHE:
            return []
        cap, ptr, _ = vec(e, c.regs[10])
        return [(ptr, align_size(16 * cap))] if cap else []

    def D(self, c):
        return align_size(16 * c.regs[16])

    def P(self, c):
        return sc_p(c.regs[14], c.regs[16])

    def stop(self, c, x, mem):
        return stop_exact(c, x, self.P(c), False)


def eq_kernel(pt):
    out = [(0, 0)] * (1 << len(pt))
    out[0] = (1, 0)
    for k, r in enumerate(pt):
        for i in range(1 << k):
            v = out[i]
            h = e_mul(v[0], v[1], r[0], r[1])
            out[i + (1 << k)] = h
            out[i] = (v[0] ^ h[0], v[1] ^ h[1])
    return out


SCALED = align_size(16 * ((2 * 11) << 6))


class EqKernelC(Contract):
    name = 'EqKernelC'
    modules = ('Verifier.Multilinear.EqKernel',)
    shape = 'alloc'
    stops = True

    def pre(self, c):
        s, p, n, sp = c.regs[10], c.regs[11], c.regs[12], c.sp
        if s % 8 or not dst_ok(sp, s, 24) or not off_free(c, s, 24):
            return 'slot'
        if n and not off_free(c, p, 16 * n):
            return 'OffFreeH point'
        if n >= 59:
            return 'len'
        if n and (p % 8 or not read_ok(sp, p, 16 * n)):
            return 'point'
        return None

    def snap(self, c):
        e, p, n = c.emu, c.regs[11], c.regs[12]
        return [(e.peek(p + 16 * k), e.peek(p + 16 * k + 8)) for k in range(n)]

    def post(self, c, r):
        e, s, n = c.emu, c.regs[10], c.regs[12]
        cap, ptr, ln = vec(e, s)
        if n > 16:
            return None if ln == 1 << n else 'length'
        want = eq_kernel(c.data)
        if 'k2-ek-one' in MUT:
            want = [(1, 0)] + want[1:]
        got = [(e.peek(ptr + 16 * k), e.peek(ptr + 16 * k + 8)) for k in range(ln)]
        return None if ln <= cap and got == want else 'table'

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 24

    def bufs(self, c, r):
        cap, ptr, _ = vec(c.emu, c.regs[10])
        return [(ptr, align_size(16 * cap))] if cap else []

    def D(self, c):
        return align_size(16 * (1 << c.regs[12]))

    def P(self, c):
        return self.D(c) + (SCALED if c.regs[12] >= 9 else 0)

    def stop(self, c, x, mem):
        return stop_exact(c, x, self.P(c), False)


CONTRACTS = {'k2pending': [SampleC(), GrindCheckC(), NextScalarsC(), SumcheckC(), EqKernelC()],
             'k2sample': [SampleC()], 'k2grind': [GrindCheckC()], 'k2ns': [NextScalarsC()],
             'k2sc': [SumcheckC()], 'k2ek': [EqKernelC()]}

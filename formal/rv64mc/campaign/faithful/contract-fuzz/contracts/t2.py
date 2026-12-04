# Wave T2's sponge and transcript contracts (`ProofF/Shared/Contracts/Transcript.lean`): `DuplexC`, `SampleC`,
# `NextScalarC`, `GrindCheckC`, against a Python port of `transcript.rs` (`Sponge`, `Transcript`). `MUT` names a
# deliberate mutation: `duplex-skip-tag` (the reference writes a zero tag), `sample-swap` (limbs swapped),
# `next-noobserve` (the reference does not absorb), `grind-mask-off1` (the mask one bit short), `grind-err-code`
# (`GrindCheckC`'s `Err` word: `GrindingNonce` taken for `4`), `next-errword-low` (`NextScalarC`'s `ErrWordOk` bound
# `2` for `31`).
import bcmodel
from contracts.common import Contract, read_ok, dst_ok, apart, stop_fail, off_free, MUT

M64 = (1 << 64) - 1
SPONGE, TRANSCRIPT, PROOF = 328, 360, 48
SP_STATE, SP_PENDING, SP_NPENDING, SP_GROUND = 24, 224, 320, 0
TR_PROOF, TR_STREAM, TR_OPENING, TR_CHECKED = 328, 336, 344, 352
RESULT_E = 24
STREAM_EXHAUSTED, GRINDING_NONCE, ERR_VARIANTS = 2, 3, 31


def grind_err_ok(w):
    """`GrindCheckC`'s `none` arm's word: `StreamExhausted` or `GrindingNonce`."""
    return w in (STREAM_EXHAUSTED, 4 if 'grind-err-code' in MUT else GRINDING_NONCE)


def err_word_ok(w):
    """`ErrWordOk`: the `VerifierError` discriminant names a variant."""
    return w < (2 if 'next-errword-low' in MUT else ERR_VARIANTS)
OK_UNIT = M64


def read_sponge(e, a):
    st = [e.peek(a + SP_STATE + 8 * k) for k in range(25)]
    pend = [(e.peek(a + SP_PENDING + 24 * k), e.peek(a + SP_PENDING + 24 * k + 8), e.peek(a + SP_PENDING + 24 * k + 16))
            for k in range(4)]
    n = e.peek(a + SP_NPENDING)
    g = None if e.peek(a + SP_GROUND) == 0 else (e.peek(a + SP_GROUND + 8), e.peek(a + SP_GROUND + 16))
    return {'state': st, 'pending': pend, 'n': n, 'ground': g}


def sponge_ok(s):
    return s['n'] <= 4


def duplex(s):
    inp = list(s['state'])
    for k in range(16):
        inp[k] = 0
    for i in range(s['n']):
        c0, c1, tag = s['pending'][i]
        inp[4 * i:4 * i + 4] = [c0, c1, 0, 0 if 'duplex-skip-tag' in MUT else tag]
    s['state'] = bcmodel.keccak_f(inp)
    s['n'] = 0


class Panic(Exception):
    pass


def absorb(s, v, tag):
    if s['ground'] is not None:
        raise Panic()
    if s['n'] == 4:
        duplex(s)
    s['pending'][s['n']] = (v[0], v[1], tag)
    s['n'] += 1


def sample(s):
    if s['ground'] is not None:
        g = s['ground']
        s['ground'] = None
        return g
    duplex(s)
    return (s['state'][0], s['state'][1])


def sponge_eq(e, a, s):
    """`SpongeAt m a s`: lanes, the first `n` waiting slots, the count, the ground."""
    t = read_sponge(e, a)
    if t['state'] != s['state'] or t['n'] != s['n'] or t['ground'] != s['ground']:
        return False
    return t['pending'][:s['n']] == s['pending'][:s['n']]


def read_transcript(e, a):
    q = e.peek(a + TR_PROOF)
    cap, ptr, ln = e.peek(q), e.peek(q + 8), e.peek(q + 16)
    return {'proof': q, 'cap': cap, 'ptr': ptr, 'len': ln, 'off': e.peek(a + TR_STREAM),
            'opening': e.peek(a + TR_OPENING),
            'checked': e.rb(a + TR_CHECKED), 'sponge': read_sponge(e, a)}


def vec(e, a):
    return e.peek(a), e.peek(a + 8), e.peek(a + 16)


def proof_blocks(e, q):
    """`ProofAtH`'s `bs`: the stream's buffer, the openings' buffer, then each phase's buffer and its paths' leaf and
    siblings buffers (`(addr, alignSize)`, none for capacity zero)."""
    bs = []

    def buf(ptr, nbytes):
        if nbytes:
            bs.append((ptr, align_size(nbytes)))
    cap, ptr, _ = vec(e, q)
    buf(ptr, 16 * cap)
    ocap, optr, oln = vec(e, q + 24)
    buf(optr, 24 * ocap)
    for i in range(min(oln, 1 << 12)):
        pcap, pptr, pln = vec(e, optr + 24 * i)
        buf(pptr, 56 * pcap)
        for j in range(min(pln, 1 << 16)):
            p = pptr + 56 * j
            buf(e.peek(p + 8), 8 * e.peek(p))
            buf(e.peek(p + 32), 32 * e.peek(p + 24))
    return bs


def transc_pre(c, a):
    sp, e = c.sp, c.emu
    if a % 8 or not dst_ok(sp, a, TRANSCRIPT):
        return 'DstOk transcript'
    t = read_transcript(e, a)
    if not read_ok(sp, t['proof'], PROOF):
        return 'ReadOk proof'
    if not apart(t['proof'], PROOF, a, TRANSCRIPT):
        return 'proof overlaps transcript'
    if t['cap'] and not apart(t['ptr'], 16 * t['cap'], a, TRANSCRIPT):
        return 'stream buffer overlaps transcript'
    if t['cap'] and t['ptr'] % 8:
        return 'stream buffer unaligned (ProofAtH: InHeapB)'
    if t['off'] > t['len'] or not sponge_ok(t['sponge']):
        return 'TranscriptAtH shape'
    if e.peek(a + TR_OPENING) > e.peek(t['proof'] + 24 + 16):
        return 'opening_le'
    bs = proof_blocks(e, t['proof'])
    if any(b % 8 for b, _ in bs):
        return 'a proof block unaligned (InHeapB)'
    if len(set(b for b, _ in bs)) != len(bs):
        return 'proof blocks not distinct (nodup)'
    return None


class DuplexC(Contract):
    name = 'DuplexC'
    modules = ('Verifier.Transcript.Sponge.Duplex',)

    def pre(self, c):
        a = c.regs[10]
        if a % 8 or not dst_ok(c.sp, a, SPONGE):
            return 'DstOk sponge'
        return None if sponge_ok(read_sponge(c.emu, a)) else 'n_pending > 4'

    def snap(self, c):
        return read_sponge(c.emu, c.regs[10])

    def post(self, c, r):
        s = c.data
        duplex(s)
        return None if sponge_eq(c.emu, c.regs[10], s) else 'sponge differs'

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + SPONGE


class SampleC(DuplexC):
    name = 'SampleC'
    modules = ('Verifier.Transcript.Transcript.Sample',)

    def post(self, c, r):
        s = c.data
        v = sample(s)
        if 'sample-swap' in MUT:
            v = (v[1], v[0])
        if (r[10], r[11]) != v:
            return 'challenge differs'
        return None if sponge_eq(c.emu, c.regs[10], s) else 'sponge differs'


def next_scalar_ref(e, t):
    """`(outcome, value, sponge)`: `ok`, `err` or `panic`."""
    if t['off'] >= t['len']:
        return 'err', None
    v = (e.peek(t['ptr'] + 16 * t['off']), e.peek(t['ptr'] + 16 * t['off'] + 8))
    if 'next-noobserve' not in MUT:
        absorb(t['sponge'], v, 1)
    return 'ok', v


class NextScalarC(Contract):
    name = 'NextScalarC'
    modules = ('Verifier.Transcript.Transcript.NextScalar',)
    stops = True

    def pre(self, c):
        res, a, sp = c.regs[10], c.regs[11], c.sp
        r = transc_pre(c, a)
        if r:
            return r
        if res % 8 or not dst_ok(sp, res, RESULT_E):
            return 'DstOk slot'
        t = read_transcript(c.emu, a)
        if not apart(res, RESULT_E, a, TRANSCRIPT) or not apart(res, RESULT_E, t['proof'], PROOF):
            return 'slot overlaps'
        if t['cap'] and not apart(t['ptr'], 16 * t['cap'], res, RESULT_E):
            return 'slot overlaps the stream'
        return None

    def snap(self, c):
        t = read_transcript(c.emu, c.regs[11])
        try:
            out = next_scalar_ref(c.emu, t)
        except Panic:
            out = ('panic', None)
        return out, t

    def stop(self, c, x, mem):
        return stop_fail(c, x, c.data[0][0] == 'panic')

    def post(self, c, r):
        (kind, v), t = c.data
        e, res, a = c.emu, c.regs[10], c.regs[11]
        if kind == 'panic':
            return 'returned where absorb panics'
        if kind == 'err':
            if e.peek(res) != 1 or e.peek(res + 8) == OK_UNIT:
                return 'Err slot'
            return None if err_word_ok(e.peek(res + 8)) else 'Err word %d: ErrWordOk' % e.peek(res + 8)
        if e.peek(res) != 0 or (e.peek(res + 8), e.peek(res + 16)) != v:
            return 'Ok slot'
        if e.peek(a + TR_STREAM) != t['off'] + 1:
            return 'stream offset'
        if e.peek(a + TR_PROOF) != t['proof'] or e.peek(a + TR_OPENING) != t['opening'] or \
                e.rb(a + TR_CHECKED) != t['checked']:
            return 'proof reference, opening offset or checked changed'
        return None if sponge_eq(e, a, t['sponge']) else 'sponge differs'

    def out(self, c, a):
        res, tr = c.regs[10], c.regs[11]
        return res <= a < res + RESULT_E or tr <= a < tr + TRANSCRIPT


def grind_ref(e, t, bits):
    if bits == 0:
        return 'ok'
    if t['off'] >= t['len']:
        return 'err'
    v = (e.peek(t['ptr'] + 16 * t['off']), e.peek(t['ptr'] + 16 * t['off'] + 8))
    t['off'] += 1
    s = t['sponge']
    absorb(s, v, 4)
    duplex(s)
    s['ground'] = (s['state'][0], s['state'][1])
    pow_ = s['state'][2]
    if t['checked'] & 1:
        b = bits - 1 if 'grind-mask-off1' in MUT else bits
        mask = M64 if b >= 64 else (1 << b) - 1
        if pow_ & mask:
            return 'err'
    return 'ok'


class GrindCheckC(Contract):
    name = 'GrindCheckC'
    modules = ('Verifier.Transcript.Transcript.GrindCheck',)
    stops = True

    def pre(self, c):
        r = transc_pre(c, c.regs[10])
        if r:
            return r
        return None if c.regs[11] < 1 << 32 else 'bits'

    def snap(self, c):
        t = read_transcript(c.emu, c.regs[10])
        try:
            out = grind_ref(c.emu, t, c.regs[11])
        except Panic:
            out = 'panic'
        return out, t

    def stop(self, c, x, mem):
        return stop_fail(c, x, c.data[0] == 'panic')

    def post(self, c, r):
        kind, t = c.data
        e, a = c.emu, c.regs[10]
        if kind == 'panic':
            return 'returned where absorb panics'
        if kind == 'err':
            return None if grind_err_ok(r[10]) else 'Err word %d, not StreamExhausted or GrindingNonce' % r[10]
        if r[10] != OK_UNIT:
            return 'Err where the Model succeeds'
        if e.peek(a + TR_PROOF) != t['proof'] or e.peek(a + TR_OPENING) != t['opening'] or \
                e.rb(a + TR_CHECKED) != t['checked']:
            return 'proof reference, opening offset or checked changed'
        if e.peek(a + TR_STREAM) != t['off']:
            return 'stream offset'
        return None if sponge_eq(e, a, t['sponge']) else 'sponge differs'

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + TRANSCRIPT

    def site(self, c):
        return 'bits %d' % c.regs[11]


from contracts.common import stop_exact
from llff import align_size


def collect_caps(n):
    return [] if n == 0 else [4 * 2 ** j for j in range(64) if j == 0 or 4 * 2 ** (j - 1) < n]


def collect_cap(n):
    """The collected `Vec<E>`'s capacity after `n` scalars: the last of `collect_caps n`, `0` for none."""
    if 'scalars-cap-len' in MUT:  # the length, not the growth's last capacity
        return n
    caps = collect_caps(n)
    return caps[-1] if caps else 0


def collect_p(n):
    caps = collect_caps(n)
    if 'scalars-P-low' in MUT:  # the last buffer alone: the growth's earlier buffers not charged
        caps = caps[-1:]
    return sum(align_size(16 * c) for c in caps)


class NextScalarsC(Contract):
    """`next_scalars(slot, transcript, count)`: `alloc`; the `Vec<E>` of the Model's scalars or `Err`; peak and
    drift `collect_p(count)`; the stop exact (no `Room`, or `absorb`'s panic at some step)."""
    name = 'NextScalarsC'
    modules = ('Verifier.Transcript.Transcript.NextScalars',)
    stops = True
    shape = 'alloc'

    def pre(self, c):
        res, a, sp = c.regs[10], c.regs[11], c.sp
        r = transc_pre(c, a)
        if r:
            return r
        if res % 8 or not dst_ok(sp, res, 24):
            return 'DstOk slot'
        t = read_transcript(c.emu, a)
        if not apart(res, 24, a, TRANSCRIPT) or not apart(res, 24, t['proof'], PROOF):
            return 'slot overlaps'
        live = {b: s for b, (s, _) in c.cap.live.items()}
        if not (off_free(live, res, 24) and off_free(live, a, TRANSCRIPT) and off_free(live, t['proof'], PROOF)):
            return 'OffFree'
        if t['cap'] and not apart(t['ptr'], 16 * t['cap'], res, 24):
            return 'slot overlaps the stream'
        return None

    def snap(self, c):
        t = read_transcript(c.emu, c.regs[11])
        vs, kind = [], 'ok'
        try:
            for _ in range(min(c.regs[12], 1 << 20)):
                k, v = next_scalar_ref(c.emu, t)
                if k == 'err':
                    kind = 'err'
                    break
                t['off'] += 1
                vs.append(v)
        except Panic:
            kind = 'panic'
        return kind, vs, t

    def P(self, c):
        return collect_p(c.regs[12])

    def D(self, c):
        return collect_p(c.regs[12])

    def stop(self, c, x, mem):
        return stop_exact(c, x, self.P(c), c.data[0] == 'panic')

    def post(self, c, r):
        kind, vs, t = c.data
        e, res, a = c.emu, c.regs[10], c.regs[11]
        if kind == 'panic':
            return 'returned where absorb panics'
        if kind == 'err':
            if e.peek(res) != M64:
                return 'Err slot'
            # `VerifierError::StreamExhausted` (`GenF.Layouts.VerifierError.StreamExhausted.tag`) in the second word
            want = 3 if 'scalars-err-code' in MUT else 2
            return None if e.peek(res + 8) == want else 'Err code %d' % e.peek(res + 8)
        cap, ptr, ln = e.peek(res), e.peek(res + 8), e.peek(res + 16)
        if ln != len(vs) or cap < ln:
            return 'Vec header'
        if cap != collect_cap(ln):
            return 'Vec capacity'
        if [(e.peek(ptr + 16 * k), e.peek(ptr + 16 * k + 8)) for k in range(ln)] != vs:
            return 'scalars differ'
        if e.peek(a + TR_PROOF) != t['proof'] or e.peek(a + TR_OPENING) != t['opening'] or \
                e.rb(a + TR_CHECKED) != t['checked']:
            return 'proof reference, opening offset or checked changed'
        if e.peek(a + TR_STREAM) != t['off']:
            return 'stream offset'
        return None if sponge_eq(e, a, t['sponge']) else 'sponge differs'

    def bufs(self, c, r):
        if 'scalars-bufs-none' in MUT:
            return []
        kind = c.data[0]
        e, res = c.emu, c.regs[10]
        if kind != 'ok' or e.peek(res) == 0:
            return []
        return [(e.peek(res + 8), align_size(16 * e.peek(res)))]

    def out(self, c, a):
        res, tr = c.regs[10], c.regs[11]
        return res <= a < res + 24 or tr <= a < tr + TRANSCRIPT

    def site(self, c):
        return 'count %d' % c.regs[12]

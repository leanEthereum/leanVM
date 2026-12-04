# Track T's transcript contracts with heap effects (`ProofF/Shared/Contracts/Merkle.lean`, `Sumcheck.lean`):
# `MerkleC` (`Transcript::merkle`) and `SumcheckC` (`sumcheck`), each `alloc`, against a Python port of
# `transcript.rs` and `merkle.rs` (`t2.py`'s sponge and transcript readers, `bcmodel`'s Keccak-256, `field.py`'s
# `E` product), never the image. Mutations: `merkle-left-right` (the reference hashes a level's pair the other way),
# `merkle-P-temp` (the peak without the leaf's buffer: the final buffer alone), `sumcheck-claim-off` (the reference's
# final claim's first limb flipped), `sumcheck-D-zero` (drift 0), `sumcheck-panic-err` (the reference takes
# `absorb`'s panic for an `Err`), `errword-low` (`ErrWordOk`'s bound `2` for `31`), `sc-cap-plus1` (`SumcheckC`'s `Ok`
# capacity pin wants the point's length plus one).
import bcmodel
from llff import align_size
from contracts.common import Contract, read_ok, dst_ok, apart, stop_exact, BOT, TOP, ALLOC, ALLOC_SIZE, MUT
from contracts.t2 import (TR_PROOF, read_transcript, transc_pre, next_scalar_ref, grind_ref, sample, sponge_eq, Panic,
                          collect_p, proof_blocks, TRANSCRIPT, PROOF, TR_STREAM, TR_OPENING, TR_CHECKED, M64,
                          ERR_VARIANTS)
from contracts.field import e_mul

RESULT_VEC, RESULT_VEC_EE, OPTION_E, PATH = 24, 40, 24, 56


def err_slot(e, res):
    """A `ResultVecE`'s or `ResultVecEE`'s `Err` arm: the niche at `res`, `ErrWordOk` at `res + 8` (`Err.f0`)."""
    if e.peek(res) != M64:
        return 'Err slot'
    w = e.peek(res + 8)
    return None if w < (2 if 'errword-low' in MUT else ERR_VARIANTS) else 'Err word %d: ErrWordOk' % w


def alloc_p(nbytes):
    """`allocP`: a block's `alignSize`, none for no bytes."""
    return 0 if nbytes == 0 else align_size(nbytes)


def off_free(c, a, n):
    """`OffFree env live a n`: outside the heap and the allocator's static, or inside one block in use at entry."""
    if n == 0 or ((a + n <= BOT or TOP <= a) and (a + n <= ALLOC or ALLOC + ALLOC_SIZE <= a)):
        return True
    b = c.cap.block_at(a)
    return b is not None and a + n <= b[0] + b[1]


def vec(e, a):
    return e.peek(a), e.peek(a + 8), e.peek(a + 16)


def heap_pre(c, a, slot, slot_n):
    """What both contracts ask of the transcript, its proof and the result slot beyond `TranscPre`: the proof's blocks
    in use, the transcript and the `Proof` off the free heap, the slot writable, 8-aligned, off the free heap, apart
    from the transcript, the `Proof` and the proof's blocks."""
    r = transc_pre(c, a)
    if r:
        return r
    e = c.emu
    q = e.peek(a + 328)
    bs = proof_blocks(e, q)
    for b in bs:
        if c.cap.live.get(b[0], (None,))[0] != b[1]:
            return 'a proof block not in use'
        if b[0] % 8:
            return 'a proof block not 8-aligned'
    if not off_free(c, a, TRANSCRIPT):
        return 'transcript in the free heap'
    if not off_free(c, q, PROOF):
        return 'Proof in the free heap'
    if slot % 8 or not dst_ok(c.sp, slot, slot_n):
        return 'DstOk slot'
    if not off_free(c, slot, slot_n):
        return 'slot in the free heap'
    if not apart(slot, slot_n, a, TRANSCRIPT) or not apart(slot, slot_n, q, PROOF):
        return 'slot overlaps the transcript or the Proof'
    if any(not apart(b, s, slot, slot_n) for b, s in bs):
        return 'slot overlaps a proof block'
    return None


def input_ok(c, a, n, tr):
    """A read-only input: readable, off the free heap, apart from the transcript."""
    if not read_ok(c.sp, a, n):
        return 'ReadOk'
    if not off_free(c, a, n):
        return 'in the free heap'
    if n and not apart(a, n, tr, TRANSCRIPT):
        return 'overlaps the transcript'
    return None


def ctz(x):
    return (x & -x).bit_length() - 1


def le_bytes(w):
    return list(w.to_bytes(8, 'little'))


def path_root(leaf_index, leaf, siblings):
    """`MerklePath::root`: the leaf's hash, then one `hash_pair` per sibling, by the position's bit."""
    node = bcmodel.keccak256(bytes(b for w in leaf for b in le_bytes(w)))
    for level, sib in enumerate(siblings):
        left = (leaf_index >> (level % 64)) & 1 == 0
        if 'merkle-left-right' in MUT:
            left = not left
        node = bcmodel.keccak256(node + sib if left else sib + node)
    return node


def merkle_ref(e, t, a, root, block_length, queries, w):
    """`Transcript::merkle`: `('err', None)` or `('ok', [(leaf ptr, leaf words)])`; `t['opening']` advanced."""
    if block_length == 0 or block_length & (block_length - 1):
        return 'err', None
    height = ctz(block_length)
    q = t['proof']
    _, optr, oln = vec(e, q + 24)
    if t['opening'] >= oln:
        return 'err', None
    _, pptr, pln = vec(e, optr + 24 * t['opening'])
    t['opening'] += 1
    paths = []
    for j in range(pln):
        p = pptr + PATH * j
        _, lptr, lln = vec(e, p)
        _, sptr, sln = vec(e, p + 24)
        paths.append((p, lptr, lln, sptr, sln, e.peek(p + 48)))
    if not all(lln == w and sln == height for _, _, lln, _, sln, _ in paths):
        return 'err', None
    if [x[5] for x in paths] != queries:
        return 'err', None
    if t['checked'] & 1:
        for _, lptr, lln, sptr, sln, idx in paths:
            leaf = [e.peek(lptr + 8 * k) for k in range(lln)]
            sibs = [e.get_bytes(sptr + 32 * k, 32) for k in range(sln)]
            if path_root(idx, leaf, sibs) != root:
                return 'err', None
    return 'ok', [(lptr, [e.peek(lptr + 8 * k) for k in range(lln)]) for _, lptr, lln, _, _, _ in paths]


class MerkleC(Contract):
    """`Transcript::merkle(slot, transcript, &root, block_length, queries.ptr, queries.len, leaf_words)`: `alloc`;
    `Ok` a new `Vec<&[K]>` of the phase's leaves, each slice inside a proof block, or `Err`; peak the larger of the
    leaf's hashing buffer and the result's; drift the result's; the stop exact (no `Room`; no Model panic)."""
    name = 'MerkleC'
    modules = ('Verifier.Transcript.Transcript.Merkle',)
    stops = True
    shape = 'alloc'

    def pre(self, c):
        rg = c.regs
        r = heap_pre(c, rg[11], rg[10], RESULT_VEC)
        if r:
            return r
        r = input_ok(c, rg[12], 32, rg[11])
        if r:
            return 'root: ' + r
        r = input_ok(c, rg[14], 8 * rg[15], rg[11])
        if r:
            return 'queries: ' + r
        if rg[15] and rg[14] % 8:
            return 'queries unaligned'
        return None if rg[13] != 0 else 'block_length 0'

    def snap(self, c):
        e, rg = c.emu, c.regs
        t = read_transcript(e, rg[11])
        t['opening'] = e.peek(rg[11] + TR_OPENING)
        root = e.get_bytes(rg[12], 32)
        queries = [e.peek(rg[14] + 8 * k) for k in range(min(rg[15], 1 << 16))]
        kind, rows = merkle_ref(e, t, rg[11], root, rg[13], queries, rg[16])
        return kind, rows, t

    def P(self, c):
        temp = 0 if 'merkle-P-temp' in MUT else alloc_p(8 * c.regs[16])
        return max(temp, alloc_p(16 * c.regs[15]))

    def D(self, c):
        return alloc_p(16 * c.regs[15])

    def stop(self, c, x, mem):
        return stop_exact(c, x, self.P(c), False)

    def post(self, c, r):
        kind, rows, t = c.data
        e, res, a = c.emu, c.regs[10], c.regs[11]
        if kind == 'err':
            return err_slot(e, res)
        cap, ptr, ln = vec(e, res)
        if ln != len(rows) or cap < ln:
            return 'Vec header'
        for k, (lptr, words) in enumerate(rows):
            sp, sl = e.peek(ptr + 16 * k), e.peek(ptr + 16 * k + 8)
            if sl != len(words) or [e.peek(sp + 8 * j) for j in range(sl)] != words:
                return 'slice %d differs' % k
            if sl and not any(b == sp and sp + 8 * sl <= b + s for b, s in proof_blocks(e, t['proof'])):
                return 'slice %d not at a proof block\'s start' % k
        if e.peek(a + TR_OPENING) != t['opening'] or e.peek(a + TR_STREAM) != t['off']:
            return 'offsets'
        if e.peek(a + TR_PROOF) != t['proof'] or e.rb(a + TR_CHECKED) != t['checked']:
            return 'proof reference or checked'
        return None if sponge_eq(e, a, t['sponge']) else 'sponge differs'

    def bufs(self, c, r):
        e, res = c.emu, c.regs[10]
        if c.data[0] != 'ok' or e.peek(res) == 0:
            return []
        return [(e.peek(res + 8), align_size(16 * e.peek(res)))]

    def out(self, c, a):
        res, tr = c.regs[10], c.regs[11]
        return res <= a < res + RESULT_VEC or tr <= a < tr + TRANSCRIPT

    def site(self, c):
        rg = c.regs
        return 'slot %s; transcript %s; root %s; queries %s (%d); leaf_words %d; checked %d; %s' % (
            c.region(rg[10], RESULT_VEC), c.region(rg[11], TRANSCRIPT), c.region(rg[12], 32),
            c.region(rg[14], 8 * rg[15]), rg[15], rg[16], c.emu.rb(rg[11] + TR_CHECKED) & 1,
            c.data[0] if c.data else '-')


def e_add(a, b):
    return a[0] ^ b[0], a[1] ^ b[1]


def e_sum(xs):
    s = (0, 0)
    for x in xs:
        s = e_add(s, x)
    return s


def poly_eval(cs, x):
    acc = (0, 0)
    for c_ in reversed(cs):
        acc = e_add(e_mul(acc[0], acc[1], x[0], x[1]), c_)
    return acc


def grinding_bits(n):
    log = 0 if n <= 1 else (n - 1).bit_length()
    return max(0, log - 3)


class Err(Exception):
    pass


def next_scalars(e, t, n):
    vs = []
    for _ in range(n):
        k, v = next_scalar_ref(e, t)
        if k == 'err':
            raise Err()
        t['off'] += 1
        vs.append(v)
    return vs


def sumcheck_ref(e, t, claim, count, eqs):
    """`sumcheck`: `('ok', point, claim)`, `('err', ..)` or `('panic', ..)`; `t` advanced."""
    point = []
    try:
        for eq in eqs:
            if eq is None:
                k, constant = next_scalar_ref(e, t)
                if k == 'err':
                    raise Err()
                t['off'] += 1
                tail = next_scalars(e, t, (count - 2) & M64)
                poly = [constant, e_add(claim, e_sum(tail))] + tail
            else:
                tail = next_scalars(e, t, (count - 1) & M64)
                s = e_sum(tail)
                poly = [e_add(claim, e_mul(eq[0], eq[1], s[0], s[1]))] + tail
            if grind_ref(e, t, grinding_bits((count - 1 + (eq is not None)) & M64)) == 'err':
                raise Err()
            ch = sample(t['sponge'])
            point.append(ch)
            claim = poly_eval(poly, ch)
    except Err:
        return 'err', None, None
    except Panic:
        return ('err' if 'sumcheck-panic-err' in MUT else 'panic'), None, None
    return 'ok', point, claim


def sumcheck_p(count, n):
    """`sumcheckP`: the point's buffer, and for a round the tail's growth, the head and the concatenation."""
    if n == 0:
        return 0
    return alloc_p(16 * n) + collect_p(count - 1) + align_size(32) + alloc_p(16 * count)


class SumcheckC(Contract):
    """`sumcheck(slot, transcript, claim.c0, claim.c1, count, equalities.ptr, equalities.len)`: `alloc`; `Ok` a new
    `Vec<E>` of the point and the final claim, or `Err`; peak `sumcheck_p`, drift the point's buffer; the stop exact
    (no `Room`, or `absorb`'s panic in some round)."""
    name = 'SumcheckC'
    modules = ('Verifier.Transcript.Sumcheck',)
    stops = True
    shape = 'alloc'

    def eqs(self, c):
        e, a, n = c.emu, c.regs[15], c.regs[16]
        out = []
        for k in range(min(n, 1 << 12)):
            q = a + OPTION_E * k
            out.append(None if e.peek(q) == 0 else (e.peek(q + 8), e.peek(q + 16)))
        return out

    def pre(self, c):
        rg = c.regs
        r = heap_pre(c, rg[11], rg[10], RESULT_VEC_EE)
        if r:
            return r
        r = input_ok(c, rg[15], OPTION_E * rg[16], rg[11])
        if r:
            return 'equalities: ' + r
        if rg[16] and rg[15] % 8:
            return 'equalities unaligned'
        if any(c.emu.peek(rg[15] + OPTION_E * k) not in (0, 1) for k in range(min(rg[16], 1 << 12))):
            return 'an Option<E> tag'
        return None if rg[14] >= 2 else 'count < 2'

    def snap(self, c):
        e, rg = c.emu, c.regs
        t = read_transcript(e, rg[11])
        kind, point, claim = sumcheck_ref(e, t, (rg[12], rg[13]), rg[14], self.eqs(c))
        if kind == 'ok' and 'sumcheck-claim-off' in MUT:
            claim = (claim[0] ^ 1, claim[1])
        return kind, point, claim, t

    def P(self, c):
        return sumcheck_p(c.regs[14], c.regs[16])

    def D(self, c):
        return 0 if 'sumcheck-D-zero' in MUT else alloc_p(16 * c.regs[16])

    def stop(self, c, x, mem):
        return stop_exact(c, x, self.P(c), c.data[0] == 'panic')

    def post(self, c, r):
        kind, point, claim, t = c.data
        e, res, a = c.emu, c.regs[10], c.regs[11]
        if kind == 'panic':
            return 'returned where absorb panics'
        if kind == 'err':
            return err_slot(e, res)
        cap, ptr, ln = vec(e, res)
        if ln != len(point):
            return 'Vec header'
        if cap != ln + (1 if 'sc-cap-plus1' in MUT else 0):
            return 'Vec capacity %d, length %d' % (cap, ln)
        if [(e.peek(ptr + 16 * k), e.peek(ptr + 16 * k + 8)) for k in range(ln)] != point:
            return 'point differs'
        if (e.peek(res + 24), e.peek(res + 32)) != claim:
            return 'claim differs'
        if e.peek(a + TR_STREAM) != t['off'] or e.peek(a + TR_OPENING) != t['opening']:
            return 'offsets'
        if e.peek(a + TR_PROOF) != t['proof'] or e.rb(a + TR_CHECKED) != t['checked']:
            return 'proof reference or checked'
        return None if sponge_eq(e, a, t['sponge']) else 'sponge differs'

    def bufs(self, c, r):
        e, res = c.emu, c.regs[10]
        if c.data[0] != 'ok' or e.peek(res) == 0:
            return []
        return [(e.peek(res + 8), align_size(16 * e.peek(res)))]

    def out(self, c, a):
        res, tr = c.regs[10], c.regs[11]
        return res <= a < res + RESULT_VEC_EE or tr <= a < tr + TRANSCRIPT

    def site(self, c):
        rg = c.regs
        return 'slot %s; transcript %s; equalities %s (%d, %s); count %d; %s' % (
            c.region(rg[10], RESULT_VEC_EE), c.region(rg[11], TRANSCRIPT), c.region(rg[15], OPTION_E * rg[16]),
            rg[16], ''.join('n' if x is None else 's' for x in self.eqs(c))[:8], rg[14],
            c.data[0] if c.data else '-')

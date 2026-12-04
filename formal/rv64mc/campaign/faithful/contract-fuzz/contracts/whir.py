# Wave W1's contracts (`Rv64mcFaithful/ProofF/Whir/Contracts.lean`) and `DuplexC`
# (T2's, `Shared/Contracts/Transcript.lean`), each with a Python port of its Model function (`Rv64mc/Model/Whir.lean`,
# `Rv64mc/Model/Sponge.lean`), definition by definition. `MUT` names a deliberate mutation (`queries-pre-bl0` drops a
# `Pre` conjunct, `foldrow-stop-room` narrows a stop):
#   lanes-noreverse   `lanesOfRust` keeps level 0's row in order
#   at-root           `SubspaceRust.at` multiplies by the root instead of the inverse
#   roots-layer-off   `subspaceRootsLoop`'s layer starts at `K(1)` (`i` from 0) instead of `K(2)`
#   config-rate-off   `configLoop` subtracts the later reduction (1) at level 1 too
#   queries-no-ground `SpongeRust.sample` ignores the ground challenge (always permutes)
#   foldrow-pair      `foldRowStep` swaps `F` and `G`
#   duplex-out-short  `DuplexC`'s `Out` misses the sponge's last doubleword (`n_pending`)
#   config-err-tag    `DeriveConfigC`'s error arm expects another tag (a mutation on an error cut)
#   config-err-word   `DeriveConfigC`'s and `SampleQueriesC`'s `ErrWordOk` bound taken 30 lower (any word but 0 fails)
from contracts.common import Contract, MUT, read_ok, dst_ok, apart, stop_exact, BOT, TOP, ALLOC, ALLOC_SIZE, STACKLIM, \
    STACKTOP
from contracts.field import clmul, reduce, e_mul
import bcmodel
from llff import align_size

M64 = (1 << 64) - 1
# `DeriveConfig.data`'s slices: the window `WhirConfigAtH`'s `env.data` words lie in (`entryOk`)
QUERIES_LO, QUERIES_HI = 0xa0000bb8, 0xa0001928
VEC, SUBSPACE, RESULT_CONFIG, RESULT_VEC, SPONGE, ROUND = 24, 48, 64, 24, 328, 32
ERR = M64                                        # `ResultWhirConfig.Err.tag`, `ResultVecU64.Err.tag`
MIN_SIZE = 16                                    # `minSize`
ERR_VARIANTS = 31                                # `errVariants`


def err_word_ok(w):
    """`ErrWordOk`'s bound on the `Err` payload `w` (at `Err.f0 = 8`)."""
    return w + (30 if 'config-err-word' in MUT else 0) < ERR_VARIANTS


# ---- K and E (`Model/Field.lean`) ----
def kmul(a, b):
    return reduce(clmul(a, b))


def ksq(a):
    return reduce(clmul(a, a))


def emul(a, b):
    return e_mul(a[0], a[1], b[0], b[1])


def eadd(a, b):
    return (a[0] ^ b[0], a[1] ^ b[1])


def mul_ke(e, k):
    """`mulKE`: both limbs by `baseMul`."""
    return (kmul(e[0], k), kmul(e[1], k))


def abuf(n):
    return 0 if n == 0 else align_size(n)


# ---- the Model functions ----
def lanes_of_rust(level, row):
    if level == 0:
        r = list(row) if 'lanes-noreverse' in MUT else row[::-1]
        return [(w, 0) for w in r]
    return [(row[2 * i], row[2 * i + 1]) for i in range(len(row) // 2)]


def subspace_roots_rust(n):
    lo = 0 if 'roots-layer-off' in MUT else 1
    roots, layer = [1], [1 << (i % 64) for i in range(lo, n + lo)]
    for _ in range(n):
        root = roots[-1]
        layer = [ksq(v) ^ kmul(root, v) for v in layer]
        if not layer:
            return None
        roots.append(layer[0])
        layer = layer[1:]
    return roots


def subspace_at(roots, inverses, x):
    out, basis = [], x
    for root, inv in zip(roots, inverses):
        out.append(kmul(basis, root if 'at-root' in MUT else inv))
        basis = ksq(basis) ^ kmul(root, basis)
    return out


QUERY_TABLE = [
    [[230,60,42], [225,58,38], [222,57,35], [220,56,34], [219,55,33,27], [218,55,32,25],
     [218,55,32,24], [218,55,32,23], [218,55,32,23,20], [218,55,32,23,19], [218,55,32,23,18],
     [218,55,32,23,18], [218,55,32,23,18,16], [218,55,32,23,18,15], [218,55,32,23,18,15]],
    [[112,47,35], [111,46,32], [110,45,31], [110,45,29], [109,44,29,24], [109,44,28,23],
     [109,44,28,22], [109,44,28,21], [109,44,28,21,18], [109,44,28,21,17], [109,44,28,21,17],
     [109,44,28,21,17], [109,44,28,21,17,15], [109,44,28,21,17,15], [109,44,28,21,17,15]],
    [[74,39,30], [74,38,28], [73,37,27], [73,37,26], [73,37,25,22], [73,37,25,20], [73,37,25,20],
     [73,37,25,19], [73,37,25,19,17], [73,37,25,19,16], [73,37,25,19,16], [73,37,25,19,16],
     [73,37,25,19,16,15], [73,37,25,19,16,14], [73,37,25,19,16,15]],
    [[56,33,27], [55,32,25], [55,32,24], [55,32,23], [55,32,23,20], [55,32,23,19], [55,32,23,18],
     [55,32,23,18], [55,32,23,18,16], [55,32,23,18,15], [55,32,23,18,15], [55,32,23,18,15],
     [55,32,23,18,15,14], [55,32,23,18,16,14], [55,32,23,18,16,14]]]


def whir_queries_rust(log_n, rate):
    if rate < 1 or rate - 1 >= len(QUERY_TABLE):
        return None
    row = QUERY_TABLE[rate - 1]
    if log_n < 16 or log_n - 16 >= len(row):
        return None
    return row[log_n - 16]


def config_loop(fuel, remaining, folds, rates):
    while fuel > 0 and remaining > 5:
        red = 3 if len(folds) == 1 else 1
        if 'config-rate-off' in MUT:
            red = 1
        rates = rates + [(rates[-1] if rates else 0) + (folds[-1] if folds else 0) - red]
        fold = min(4, remaining)
        remaining -= fold
        folds = folds + [fold]
        fuel -= 1
    return folds, rates


def derive_config_rust(log_n, rate):
    q = whir_queries_rust(log_n, rate)
    if q is None:
        return None
    n6 = max(0, log_n - 6)
    folds, rates = config_loop(n6, n6, [6], [rate])
    return (rates, folds, q) if len(q) == len(folds) else None


def log2_strict(v):
    return (v & -v).bit_length() - 1 if v != 0 and v & (v - 1) == 0 else None


class SpongeR:
    """`SpongeRust`, the waiting scalars cut at `n_pending` (the slots past it are not read)."""
    __slots__ = ('state', 'pending', 'n', 'ground')

    def __init__(self, state, pending, n, ground):
        self.state, self.pending, self.n, self.ground = list(state), list(pending), n, ground

    def key(self):
        return (tuple(self.state), tuple(self.pending[:self.n]), self.n, self.ground)

    def duplex(self):
        inp = list(self.state)
        for i in range(16):
            inp[i] = 0
        for i, (c0, c1, tag) in enumerate(self.pending[:self.n]):
            inp[4 * i:4 * i + 4] = [c0, c1, 0, tag]
        return SpongeR(bcmodel.keccak_f(inp), self.pending, 0, self.ground)

    def sample(self):
        if self.ground is not None and 'queries-no-ground' not in MUT:
            return self.ground, SpongeR(self.state, self.pending, self.n, None)
        r = self.duplex()
        if 'queries-no-ground' in MUT:
            r.ground = None
        return (r.state[0], r.state[1]), r


def sample_queries_rust(sponge, bl, count):
    """`(sampleQueriesRust bl count).run t` on the sponge: `None`, or the positions and the next sponge."""
    depth = log2_strict(bl)
    if depth is None:
        return None
    res, s = [], sponge
    while len(res) < count:
        e, s = s.sample()
        word = e[0] | e[1] << 64
        shift = 0
        while shift + depth <= 128 and len(res) < count:
            res.append(((word >> (shift % 128)) & M64) & ((bl - 1) & M64))
            shift += depth
    return res, s


def fold_row_rust(values, x, rounds):
    v = list(values)
    for alpha, beta in rounds:
        aff = eadd(alpha, mul_ke(beta, x))
        half = len(v) // 2
        for i in range(half):
            f, g = v[2 * i], v[2 * i + 1]
            if 'foldrow-pair' in MUT:
                f, g = g, f
            v[i] = eadd(g, emul(aff, f))
        v = v[:half]
    return v[0] if len(v) == 1 else None


# ---- memory ----
def read_vec(e, a, sz=8, limit=1 << 22):
    """A `Vec` header at `a`: `(cap, ptr, len)`."""
    return e.peek(a), e.peek(a + 8), e.peek(a + 16)


def vec_words(e, a, per=1, limit=1 << 22):
    cap, ptr, ln = read_vec(e, a)
    if ln > limit:
        return None
    w = [e.peek(ptr + 8 * k) for k in range(per * ln)]
    return [tuple(w[per * k:per * k + per]) if per > 1 else w[k] for k in range(ln)]


def buf_of(e, a, sz):
    cap, ptr, _ = read_vec(e, a)
    return [(ptr, align_size(sz * cap))] if cap else []


def vec_ok(e, a, sz):
    """`VecAtH`'s header facts: `len <= cap`, the buffer below `2^64`."""
    cap, ptr, ln = read_vec(e, a)
    return ln <= cap and ptr + sz * cap < 1 << 64


def sponge_at(e, a):
    """`SpongeAt m a r` read back, or None where no `r` fits (alignment, `Inv`, the ground's tag)."""
    if a % 8:
        return None
    tag, n = e.peek(a), e.peek(a + 320)
    if tag not in (0, 1) or n > 4:
        return None
    ground = (e.peek(a + 8), e.peek(a + 16)) if tag else None
    state = [e.peek(a + 24 + 8 * k) for k in range(25)]
    pend = [(e.peek(a + 224 + 24 * k), e.peek(a + 232 + 24 * k), e.peek(a + 240 + 24 * k)) for k in range(n)]
    return SpongeR(state, pend, n, ground)


def slot_h(sp, a, n):
    return a % 8 == 0 and sp <= a and a + n <= STACKTOP


def prot_h(c, a, n):
    """`ProtH env live sp a n`."""
    if a + n >= 1 << 64:
        return False
    if n == 0:
        return True
    if a < c.sp and STACKLIM < a + n:
        return False
    if a < ALLOC + ALLOC_SIZE and ALLOC < a + n:
        return False
    lo, hi = max(a, BOT), min(a + n, TOP)
    while lo < hi:
        b = c.cap.block_at(lo)
        if b is None:
            return False
        lo = b[0] + b[1]
    return True


def in_live(c, blk):
    b = c.cap.live.get(blk[0])
    return b is not None and b[0] == blk[1]


def room(c, P):
    return c.tau + P + MIN_SIZE <= TOP


class HeapC(Contract):
    """The heap contracts' stop: `HeapStop`, `a0 = 2` only without `Room` for `P` (and `fail_ok`, the Model's failure,
    for an exact-stop contract: `ContractXTH`)."""
    shape = 'alloc'
    stops = True

    def stop(self, c, x, mem):
        return stop_exact(c, x, self.P(c), self.fail_ok(c))

    def stop_ok(self, c):
        """`fuzz_whir.py`'s reading of the same stop, `a0` checked apart."""
        return not room(c, self.P(c)) or self.fail_ok(c)

    def fail_ok(self, c):
        return False

    def D(self, c):
        return self.P(c)


def sret_out(c, a, n):
    return c.regs[10] <= a < c.regs[10] + n


class LanesOfC(HeapC):
    """`lanes_of(level, row)`: `(sret, level, row, len)`, a fresh `Vec<E>` of `lanesOfRust`."""
    name = 'LanesOfC'
    modules = ('Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.Closure0',)

    def pre(self, c):
        sret, row, n, sp = c.regs[10], c.regs[12], c.regs[13], c.sp
        if not slot_h(sp, sret, VEC):
            return 'SlotH sret'
        if n == 0:  # `row = [] ∨ …`
            return None
        if row % 8 or not read_ok(sp, row, 8 * n):
            return 'WordsH row: aligned, ReadOk'
        if not prot_h(c, row, 8 * n):
            return 'WordsH row: ProtH'
        if not apart(sret, VEC, row, 8 * n):
            return 'Apart'
        return None

    def snap(self, c):
        n = c.regs[13]
        if n > 1 << 20:
            return None
        return [c.emu.peek(c.regs[12] + 8 * k) for k in range(n)]

    def want(self, c):
        return lanes_of_rust(c.regs[11], c.data)

    def post(self, c, r):
        if c.data is None:
            return 'too large to check'
        a = c.regs[10]
        if not vec_ok(c.emu, a, 16):
            return 'Vec header'
        got = vec_words(c.emu, a, 2)
        return None if got == self.want(c) else 'lanes differ (level %d, len %d)' % (c.regs[11], c.regs[13])

    def out(self, c, a):
        return sret_out(c, a, VEC)

    def P(self, c):
        n = c.regs[13]
        return abuf(16 * (n if c.regs[11] == 0 else n // 2))

    def bufs(self, c, r):
        return buf_of(c.emu, c.regs[10], 16)

    def site(self, c):
        return 'a1=%d; sret %s; row %s; len %s' % (c.regs[11], c.region(c.regs[10], VEC),
                                                  c.region(c.regs[12], 8 * c.regs[13]), c.regs[13])


class SubspaceAtC(HeapC):
    """`Subspace::at(&self, x)`: `(sret, self, x)`, a fresh `Vec<K>` of `SubspaceRust.at`."""
    name = 'SubspaceAtC'
    modules = ('Verifier.Whir.Subspace.At',)

    def pre(self, c):
        sret, s, sp, e = c.regs[10], c.regs[11], c.sp, c.emu
        if not slot_h(sp, sret, VEC):
            return 'SlotH sret'
        if s % 8 or not read_ok(sp, s, SUBSPACE):
            return 'self aligned, ReadOk'
        if not prot_h(c, s, SUBSPACE):
            return 'ProtH self'
        if not apart(sret, VEC, s, SUBSPACE):
            return 'Apart'
        for off, what in ((0, 'roots'), (24, 'inverses')):
            if not vec_ok(e, s + off, 8):
                return 'SubspaceAtH %s header' % what
            if any(not in_live(c, b) for b in buf_of(e, s + off, 8)):
                return 'SubspaceAtH %s buffer not a block in use' % what
        return None

    def snap(self, c):
        s = c.regs[11]
        return vec_words(c.emu, s, 1, 1 << 16), vec_words(c.emu, s + 24, 1, 1 << 16)

    def post(self, c, r):
        roots, invs = c.data
        if roots is None or invs is None:
            return 'too large to check'
        if not vec_ok(c.emu, c.regs[10], 8):
            return 'Vec header'
        got = vec_words(c.emu, c.regs[10])
        return None if got == subspace_at(roots, invs, c.regs[12]) else 'values differ (%d roots)' % len(roots)

    def out(self, c, a):
        return sret_out(c, a, VEC)

    def P(self, c):
        return abuf(8 * c.emu.peek(c.regs[11] + 16)) if c.data is None else abuf(8 * len(c.data[0]))

    def bufs(self, c, r):
        return buf_of(c.emu, c.regs[10], 8)

    def site(self, c):
        s = c.regs[11]
        return 'sret %s; self %s; roots %s; inverses %s; len %d/%d' % (
            c.region(c.regs[10], VEC), c.region(s, SUBSPACE), c.region(c.emu.peek(s + 8), 8),
            c.region(c.emu.peek(s + 32), 8), c.emu.peek(s + 16), c.emu.peek(s + 40))


class SubspaceRootsC(HeapC):
    """`subspace_roots(log_n)`: `(sret, log_n)`, a fresh `Vec<K>` of `subspaceRootsRust`."""
    name = 'SubspaceRootsC'
    modules = ('Verifier.Whir.SubspaceRoots',)

    def pre(self, c):
        return None if slot_h(c.sp, c.regs[10], VEC) else 'SlotH sret'

    def post(self, c, r):
        if c.regs[11] > 4096:
            return 'too large to check'
        want = subspace_roots_rust(c.regs[11])
        if want is None:
            return 'the Model fails (post False)'
        if not vec_ok(c.emu, c.regs[10], 8):
            return 'Vec header'
        return None if vec_words(c.emu, c.regs[10]) == want else 'roots differ (log_n %d)' % c.regs[11]

    def out(self, c, a):
        return sret_out(c, a, VEC)

    def P(self, c):
        return 48 * c.regs[11] + 128

    def bufs(self, c, r):
        return buf_of(c.emu, c.regs[10], 8)

    def site(self, c):
        return 'sret %s; log_n %d' % (c.region(c.regs[10], VEC), c.regs[11])


class DeriveConfigC(HeapC):
    """`derive_config(log_n, log_inv_rate)`: `Ok` with a fresh `WhirConfig`, or `Err`'s tag, `ErrWordOk` and the live
    set kept."""
    name = 'DeriveConfigC'
    modules = ('Verifier.Whir.DeriveConfig',)

    def pre(self, c):
        return None if slot_h(c.sp, c.regs[10], RESULT_CONFIG) else 'SlotH sret'

    def post(self, c, r):
        e, a = c.emu, c.regs[10]
        want = derive_config_rust(c.regs[11], c.regs[12])
        if want is None:
            tag = ERR ^ 1 if 'config-err-tag' in MUT else ERR
            if e.peek(a) != tag:
                return 'not Err where the Model fails'
            return None if err_word_ok(e.peek(a + 8)) else 'Err word %d not below errVariants' % e.peek(a + 8)
        rates, folds, q = want
        for off, xs, what in ((0, rates, 'log_inv_rates'), (24, folds, 'folds')):
            if not vec_ok(e, a + off, 8) or vec_words(e, a + off) != xs:
                return '%s differ' % what
        qp, ql = e.peek(a + 48), e.peek(a + 56)
        if ql != len(q) or [e.peek(qp + 8 * k) for k in range(ql)] != q:
            return 'queries differ'
        # `env.data` membership: each word 8-aligned and inside `DeriveConfig.data`'s slices (the words, above, are
        # the image's read-only data, which the frame check keeps)
        if qp % 8 or not (QUERIES_LO <= qp and qp + 8 * ql <= QUERIES_HI):
            return 'queries %x not in DeriveConfig.data' % qp
        return None

    def out(self, c, a):
        return sret_out(c, a, RESULT_CONFIG)

    def P(self, c):
        return 256

    def bufs(self, c, r):
        e, a = c.emu, c.regs[10]
        return [] if e.peek(a) == ERR else buf_of(e, a, 8) + buf_of(e, a + 24, 8)

    def site(self, c):
        e, a = c.emu, c.regs[10]
        q = '' if e.peek(a) == ERR else '; queries [%x, %x)' % (e.peek(a + 48), e.peek(a + 48) + 8 * e.peek(a + 56))
        return 'sret %s; log_n %d rate %d%s' % (c.region(a, RESULT_CONFIG), c.regs[11], c.regs[12], q)


class SampleQueriesC(HeapC):
    """`sample_queries(transcript, block_length, count)`: the Model's positions and next sponge, or `Err`'s tag and
    `ErrWordOk`."""
    name = 'SampleQueriesC'
    modules = ('Verifier.Whir.SampleQueries',)

    def pre(self, c):
        sret, t, bl, sp = c.regs[10], c.regs[11], c.regs[12], c.sp
        if not slot_h(sp, sret, RESULT_VEC):
            return 'SlotH sret'
        if bl == 0 and 'queries-pre-bl0' not in MUT:
            return 'block_length 0'
        if sponge_at(c.emu, t) is None:
            return 'SpongeAt'
        if not read_ok(sp, t, SPONGE):
            return 'ReadOk sponge'
        if not dst_ok(sp, t, SPONGE):
            return 'DstOk sponge'
        if not prot_h(c, t, SPONGE):
            return 'ProtH sponge'
        if not apart(sret, RESULT_VEC, t, SPONGE):
            return 'Apart'
        return None

    def snap(self, c):
        return sponge_at(c.emu, c.regs[11])

    def post(self, c, r):
        e, a, t = c.emu, c.regs[10], c.regs[11]
        if log2_strict(c.regs[12]) is None:
            tag = ERR ^ 1 if 'config-err-tag' in MUT else ERR
            if e.peek(a) != tag:
                return 'not Err where the Model fails'
            return None if err_word_ok(e.peek(a + 8)) else 'Err word %d not below errVariants' % e.peek(a + 8)
        if c.regs[13] > 1 << 20:
            return 'too large to check'
        want = sample_queries_rust(c.data, c.regs[12], c.regs[13])
        qs, s2 = want
        if not vec_ok(e, a, 8) or vec_words(e, a) != qs:
            return 'positions differ (block_length %x count %d)' % (c.regs[12], c.regs[13])
        got = sponge_at(e, t)
        if got is None or got.key() != s2.key():
            return 'sponge differs'
        return None

    def out(self, c, a):
        t = c.regs[11]
        return sret_out(c, a, RESULT_VEC) or t <= a < t + SPONGE

    def P(self, c):
        return abuf(8 * c.regs[13])

    def bufs(self, c, r):
        e, a = c.emu, c.regs[10]
        return [] if e.peek(a) == ERR else buf_of(e, a, 8)

    def site(self, c):
        d = c.data
        return 'sret %s; transcript %s; ground %s; block_length 2^%s; count %d' % (
            c.region(c.regs[10], RESULT_VEC), c.region(c.regs[11], SPONGE),
            '?' if d is None else ('some' if d.ground else 'none'), log2_strict(c.regs[12]), c.regs[13])


class FoldRowC(HeapC):
    """`fold_row(values, x, rounds)`: consumes the `Vec<E>` at `a0`; `foldRowRust`'s value in `a0`, `a1`; stops
    exactly where it fails."""
    name = 'FoldRowC'
    modules = ('Verifier.Whir.FoldRow',)
    shape = 'consume'

    def pre(self, c):
        a, rp, n, sp, e = c.regs[10], c.regs[12], c.regs[13], c.sp, c.emu
        if not slot_h(sp, a, VEC):
            return 'SlotH values'
        if not vec_ok(e, a, 16):
            return 'EVecAtH header'
        own = buf_of(e, a, 16)
        if any(not in_live(c, b) for b in own):
            return 'own not in use'
        if not read_ok(sp, rp, ROUND * n):
            return 'rounds ReadOk'
        if not prot_h(c, rp, ROUND * n):
            return 'ProtH rounds'
        if n == 0:  # `rs = [] ∨ …`
            return None
        if rp % 8:
            return 'rounds aligned'
        if any(not apart(b, s, rp, ROUND * n) for b, s in own):
            return 'OffBlocksH'
        return None

    def snap(self, c):
        a, rp, n, e = c.regs[10], c.regs[12], c.regs[13], c.emu
        if n > 1 << 16 or e.peek(a + 16) > 1 << 20:
            return None
        rounds = [((e.peek(rp + 32 * k), e.peek(rp + 32 * k + 8)), (e.peek(rp + 32 * k + 16), e.peek(rp + 32 * k + 24)))
                  for k in range(n)]
        site = 'values %s, buffer %s, len %d; rounds %s, %d' % (
            c.region(a, VEC), c.region(e.peek(a + 8), 16) if e.peek(a) else 'cap 0', e.peek(a + 16),
            c.region(rp, ROUND * n), n)
        return vec_words(e, a, 2), rounds, buf_of(e, a, 16), site

    def want(self, c):
        values, rounds = c.data[:2]
        return fold_row_rust(values, c.regs[11], rounds)

    def post(self, c, r):
        if c.data is None:
            return 'too large to check'
        v = self.want(c)
        if v is None:
            return 'returned where the Model fails'
        return None if (r[10], r[11]) == v else 'value differs'

    def own(self, c):
        return c.data[2] if c.data is not None else buf_of(c.emu, c.regs[10], 16)

    def P(self, c):
        return 0

    def fail_ok(self, c):
        if 'foldrow-stop-room' in MUT:
            return False
        return c.data is not None and self.want(c) is None

    def site(self, c):
        return c.data[3] if c.data is not None else '?'


class DuplexC(Contract):
    """`Sponge::duplex(&mut self)` (pending, T2): the sponge at `a0` (`DstOk`) becomes `duplex`; writes its stack and
    the sponge; no stop; no heap (`StackW` only)."""
    name = 'DuplexC'
    modules = ('Verifier.Transcript.Sponge.Duplex',)
    shape = 'none'
    stops = False

    def pre(self, c):
        if sponge_at(c.emu, c.regs[10]) is None:
            return 'SpongeAt'
        if not dst_ok(c.sp, c.regs[10], SPONGE):
            return 'DstOk'
        return None

    def snap(self, c):
        return sponge_at(c.emu, c.regs[10])

    def post(self, c, r):
        got = sponge_at(c.emu, c.regs[10])
        return None if got is not None and got.key() == c.data.duplex().key() else 'sponge differs'

    def out(self, c, a):
        t = c.regs[10]
        return t <= a < t + SPONGE - (8 if 'duplex-out-short' in MUT else 0)

    def stop_ok(self, c):
        return False

    def site(self, c):
        return 'sponge %s; n_pending %d' % (c.region(c.regs[10], SPONGE), c.data.n if c.data else -1)


ALL = [LanesOfC(), SubspaceAtC(), SubspaceRootsC(), DeriveConfigC(), SampleQueriesC(), FoldRowC(), DuplexC()]

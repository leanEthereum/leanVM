# Track F's five allocating contracts of waves F3 and F4 (`Rv64mcFaithful/ProofF/Shared/Contracts/Multilinear.lean`
# and `Field.lean`) for the capture fuzzer, with ports of the Model (`Model.stackOffsetsRust`, `powersM`,
# `PlacementRust.eqAbove`, `eqKernelRust`, `multilinearEvalRust`) over `f1model.py`'s field. The argument predicates
# of `Shared/Repr/Multilinear.lean`: `SlotH` (8-aligned, in a window, in the caller's stack or inside a block in use at
# entry), `KeptH` (no byte below `sp` in the stack, in the allocator's static or in the heap outside the blocks in use
# at entry), `UsizeSliceH` and `ESliceH` (`field_f1.eslice`). Peaks and drifts as the Lean `stackOffsetsP`, `powersP`,
# `eqAboveP`, `eqKernelP`/`eqKernelD`, `multilinearEvalEP`. Mutations, one per contract: `f3-so-log` adds one to the
# reference's `log2`; `f3-pow-P` charges `powers` one element fewer; `f3-eqa-sel` shifts the reference's selector by
# one more bit; `f3-eqk-P` drops the `Scaler` table from `eq_kernel`'s peak; `f3-mle-ref` swaps the reference's first
# pass's halves; `mle-ret-errword` (wave F5) takes `ErrWordOk`'s bound for `0`. Each post also checks that the slices
# (and `eq_above`'s placement) are unchanged, for chaining; `multilinear_eval`'s `Err` also its word (`ErrWordOk`).
# `Pre` mutations (review of F3, M1), caught by `f3_states.py`'s unit states: `f3-so-noapart`, `f3-eqk-noapart`,
# `f3-mle-noapart` drop the slot/slice apartness; `f3-eqa-nov` drops `variables <= len`; `f3-pow-hole` admits a slot in
# a heap hole. Stop mutation: `f3-stop-P` evaluates the exact stop's `Room` at a quarter of the peak.
from contracts.common import Contract, MUT, STACKLIM, STACKTOP, BOT, TOP, ALLOC, ALLOC_SIZE, in_window, read_ok, \
    stop_exact
from contracts.field_f1 import eslice, elems
from llff import align_size
import f1model as fm

M64 = (1 << 64) - 1
TAB = align_size(16 * 1408)
ERR_VARIANTS = 31   # `ErrWordOk`'s bound, `errVariants` (`Shared/Repr/Result.lean`)


# ---- the argument predicates ----
def slot_h(c, a, n):
    """`SlotH live own sp a n` with `own = []`."""
    if a % 8:
        return 'slot not 8-aligned'
    if not in_window(a, n):
        return 'slot not in a window'
    if c.sp <= a and a + n <= STACKTOP:
        return None
    b = c.cap.block_at(a)
    if b is not None and a + n <= b[0] + b[1]:
        return None
    return 'slot neither in the caller stack nor in a block in use (%s)' % c.region(a, n)


def kept_h(c, a, n):
    """`KeptH env live [] sp a n`: no byte of `[a, a + n)` in the callee's stack, the allocator's static, or the heap
    outside the blocks in use at entry."""
    if n == 0:
        return None
    lo, hi = a, a + n
    if lo < c.sp and STACKLIM < hi:
        return 'slice in the callee stack'
    if lo < ALLOC + ALLOC_SIZE and ALLOC < hi:
        return 'slice in the allocator static'
    x, end = max(lo, BOT), min(hi, TOP)
    while x < end:
        b = c.cap.block_at(x)
        if b is None:
            return 'slice in a heap hole at %x' % x
        x = b[0] + b[1]
    return None


def usize_slice(c, ptr, n):
    """`UsizeSliceH env sp ptr len ns m` without the list (its elements are words, below `2^64`)."""
    if n and ptr % 8:
        return 'pointer not 8-aligned'
    if n and not (in_window(ptr, 8 * n) and (ptr + 8 * n <= STACKLIM or c.sp <= ptr)):
        return 'slice not readable'
    return None


def words(c, ptr, n):
    if n > 1 << 16:
        raise RuntimeError('slice of %d words: above the fuzzer\'s 2^16 bound' % n)
    return [c.emu.peek(ptr + 8 * k) for k in range(n)]


def first(*rs):
    for r in rs:
        if r is not None:
            return r
    return None


# ---- the Model, ported ----
def log2_ceil(v):
    """`log2CeilRust`: `64 - clz(saturating v - 1)`."""
    return (max(v, 1) - 1).bit_length()


def stack_offsets(ns):
    """`Model.stackOffsetsRust`."""
    largest = max(ns, default=0)
    off, total = [0] * len(ns), 0
    for size in range(largest, -1, -1):
        for i, b in enumerate(ns):
            if b == size:
                off[i] = total
                total = (total + (1 << (size % 64))) & M64
    lg = log2_ceil(total)
    return off, lg + 1 if 'f3-so-log' in MUT else lg


def powers(base, count):
    """`Model.powersM`."""
    out, p = [], fm.ONE
    for _ in range(count):
        out.append(p)
        p = fm.emul(p, base)
    return out


def eq_above(variables, index, pt):
    """`Model.PlacementRust.eqAbove`."""
    sel = index >> ((variables + (1 if 'f3-eqa-sel' in MUT else 0)) % 64)
    d = max(len(pt) - variables, 0)
    bits = [((sel >> (b % 64)) & 1, 0) for b in range(d)]
    return fm.eq_eval(bits, pt[variables:])


def eq_kernel(pt):
    """`Model.eqKernelRust`, for fewer than 64 coordinates."""
    out = [fm.ZERO] * (1 << len(pt))
    out[0] = fm.ONE
    for k, r in enumerate(pt):
        h = 1 << k
        for j in range(h):
            v = fm.emul(out[j], r)
            out[j + h] = v
            out[j] = fm.eadd(out[j], v)
    return out


def mle_eval(mle, pt):
    """`Model.multilinearEvalRust`."""
    if not (len(pt) < 64 and len(mle) == 1 << len(pt)):
        return None
    cur = list(mle)
    for k, r in enumerate(pt):
        half = len(cur) // 2
        if k == 0 and 'f3-mle-ref' in MUT and half:
            cur = cur[1:] + cur[:1]
        cur = [fm.eadd(cur[2 * i], fm.emul(fm.eadd(cur[2 * i], cur[2 * i + 1]), r)) for i in range(half)]
    return cur[0]


def evec(c, a, want):
    """`EVecAtH m' a want bufs`: the header `(cap, ptr, len)`, `len = |want|`, `cap >= len`, the elements; the blocks
    owned (`BufH`)."""
    pk = c.emu.peek
    cap, ptr, ln = pk(a), pk(a + 8), pk(a + 16)
    if ln != len(want) or cap < ln:
        return 'header (cap %d, len %d), want len %d' % (cap, ln, len(want)), []
    for k, w in enumerate(want):
        if (pk(ptr + 16 * k), pk(ptr + 16 * k + 8)) != w:
            return 'element %d differs' % k, []
    return None, ([(ptr, align_size(16 * cap))] if cap else [])


class AllocF3(Contract):
    stops = True

    def stop(self, c, x, mem):
        return stop_exact(c, x, self.P(c) // 4 if 'f3-stop-P' in MUT else self.P(c), False)

    def D(self, c):
        # a scoped contract (`ScopedTH`, `ScopedXTH`) has drift 0
        return 0 if self.shape == 'scoped' else self.P(c)


class StackOffsetsC(AllocF3):
    name = 'StackOffsetsC'
    modules = ('Verifier.Multilinear.StackOffsets',)
    shape = 'alloc'

    def pre(self, c):
        a, p, n = c.regs[10], c.regs[11], c.regs[12]
        apart = None if n == 0 or a + 32 <= p or p + 8 * n <= a or 'f3-so-noapart' in MUT else \
            'slot overlaps the sizes slice'
        return first(slot_h(c, a, 32), usize_slice(c, p, n), kept_h(c, p, 8 * n), apart)

    def snap(self, c):
        return words(c, c.regs[11], c.regs[12])

    def P(self, c):
        n = c.regs[12]
        return 0 if n == 0 else align_size(8 * n)

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 32

    def post(self, c, r):
        a, pk = c.regs[10], c.emu.peek
        off, lg = stack_offsets(c.data)
        cap, ptr, ln = pk(a), pk(a + 8), pk(a + 16)
        if ln != len(off) or cap < ln:
            return 'header (cap %d, len %d)' % (cap, ln)
        if [pk(ptr + 8 * k) for k in range(ln)] != off:
            return 'offsets differ'
        if words(c, c.regs[11], c.regs[12]) != c.data:
            return 'sizes changed'
        return None if pk(a + 24) == lg else 'log2 %d, want %d' % (pk(a + 24), lg)

    def bufs(self, c, r):
        a, pk = c.regs[10], c.emu.peek
        return [(pk(a + 8), align_size(8 * pk(a)))] if pk(a) else []

    # The Model route (`--model`): `Model.stackOffsetsRust` on the sizes, against the image's offsets and `log2`.
    model_imports = ('Rv64mc.Model.Multilinear',)
    model_src = '''open Rv64mc.Model in
def f (ns : List Nat) : String :=
  let r := stackOffsetsRust ns
  " ".intercalate ((r.1.map (toString ∘ BitVec.toNat)) ++ [toString r.2])'''

    def model_args(self, c, r):
        return tuple(c.data)

    def model_want(self, c, r):
        a, pk = c.regs[10], c.emu.peek
        return ' '.join(str(pk(pk(a + 8) + 8 * k)) for k in range(pk(a + 16))) + ' ' + str(pk(a + 24))

    def site(self, c):
        return 'slot %s, sizes %s, n %d' % (c.region(c.regs[10], 32), c.region(c.regs[11], 8 * c.regs[12]),
                                            c.regs[12])


class PowersC(AllocF3):
    name = 'PowersC'
    modules = ('Verifier.Field.Powers',)
    shape = 'alloc'

    def pre(self, c):
        a = c.regs[10]
        if 'f3-pow-hole' in MUT and a % 8 == 0 and BOT <= a and a + 24 <= TOP:
            return None
        return slot_h(c, a, 24)

    def P(self, c):
        n = c.regs[13]
        if 'f3-pow-P' in MUT:
            n = max(n - 1, 0)
        return 0 if n == 0 else align_size(16 * n)

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 24

    def post(self, c, r):
        return evec(c, c.regs[10], powers((c.regs[11], c.regs[12]), c.regs[13]))[0]

    def bufs(self, c, r):
        return evec(c, c.regs[10], powers((c.regs[11], c.regs[12]), c.regs[13]))[1]

    # The Model route (`--model`): `Model.powersM` on `base`'s limbs and `count`, against the image's elements.
    model_imports = ('Rv64mc.Model.Field',)
    model_src = '''open Rv64mc.Model in
def f : List Nat → String
  | [b0, b1, n] => " ".intercalate ((powersM (BitVec.ofNat 64 b0, BitVec.ofNat 64 b1) n).map
      fun l => s!"{l.1.toNat} {l.2.toNat}")
  | _ => "bad"'''

    def model_args(self, c, r):
        return tuple(c.regs[11:14])

    def model_want(self, c, r):
        a, pk = c.regs[10], c.emu.peek
        p = pk(a + 8)
        return ' '.join('%d %d' % (pk(p + 16 * k), pk(p + 16 * k + 8)) for k in range(pk(a + 16)))

    def site(self, c):
        return 'slot %s, count %d' % (c.region(c.regs[10], 24), c.regs[13])


class EqAboveC(AllocF3):
    name = 'EqAboveC'
    modules = ('Verifier.Multilinear.Placement.EqAbove',)
    shape = 'scoped'

    def pre(self, c):
        a, p, n = c.regs[10], c.regs[11], c.regs[12]
        if a % 8 or not read_ok(c.sp, a, 16):
            return 'placement not readable'
        r = first(kept_h(c, a, 16), eslice(c, p, n), kept_h(c, p, 16 * n))
        if r is not None:
            return r
        if 'f3-eqa-nov' in MUT:
            return None
        return None if c.emu.peek(a) <= n else 'variables %d above the point length %d' % (c.emu.peek(a), n)

    def snap(self, c):
        return c.emu.peek(c.regs[10]), c.emu.peek(c.regs[10] + 8), elems(c, c.regs[11], c.regs[12])

    def P(self, c):
        d = c.regs[12] - c.data[0] if c.data else 0
        return 0 if d <= 0 else align_size(16 * d)

    def post(self, c, r):
        v = eq_above(*c.data)
        if v is None or (r[10], r[11]) != v:
            return 'value differs'
        pk = c.emu.peek
        if (pk(c.regs[10]), pk(c.regs[10] + 8)) != c.data[:2] or elems(c, c.regs[11], c.regs[12]) != c.data[2]:
            return 'placement or point changed'
        return None

    def site(self, c):
        return 'placement %s, point %s, d %d' % (c.region(c.regs[10], 16), c.region(c.regs[11], 16 * c.regs[12]),
                                                 c.regs[12] - c.emu.peek(c.regs[10]))


class EqKernelC(AllocF3):
    name = 'EqKernelC'
    modules = ('Verifier.Multilinear.EqKernel',)
    shape = 'alloc'

    def pre(self, c):
        a, p, n = c.regs[10], c.regs[11], c.regs[12]
        r = first(slot_h(c, a, 24), eslice(c, p, n), kept_h(c, p, 16 * n))
        if r is not None:
            return r
        if n and not (a + 24 <= p or p + 16 * n <= a) and 'f3-eqk-noapart' not in MUT:
            return 'slot overlaps the point'
        return None if n < 64 else 'point of %d coordinates' % n

    def snap(self, c):
        return elems(c, c.regs[11], c.regs[12])

    def P(self, c):
        n = c.regs[12]
        return self.D(c) + (TAB if n >= 9 and 'f3-eqk-P' not in MUT else 0)

    def D(self, c):
        return align_size(16 << c.regs[12]) if c.regs[12] < 64 else 1 << 70

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 24

    def post(self, c, r):
        if elems(c, c.regs[11], c.regs[12]) != c.data:
            return 'point changed'
        return evec(c, c.regs[10], eq_kernel(c.data))[0]

    def bufs(self, c, r):
        return evec(c, c.regs[10], eq_kernel(c.data))[1]

    def site(self, c):
        return 'slot %s, point %s, n %d' % (c.region(c.regs[10], 24), c.region(c.regs[11], 16 * c.regs[12]),
                                            c.regs[12])


class MultilinearEvalEC(AllocF3):
    name = 'MultilinearEvalEC'
    modules = ('Verifier.Multilinear.MultilinearEvalE',)
    shape = 'scoped'

    def pre(self, c):
        a, t, p, n = c.regs[10], c.regs[11], c.regs[13], c.regs[14]
        r = first(slot_h(c, a, 24), eslice(c, t, c.regs[12]), kept_h(c, t, 16 * c.regs[12]), eslice(c, p, n),
                  kept_h(c, p, 16 * n))
        if r is not None or 'f3-mle-noapart' in MUT:
            return r
        if c.regs[12] and not (a + 24 <= t or t + 16 * c.regs[12] <= a):
            return 'slot overlaps the table'
        if n and not (a + 24 <= p or p + 16 * n <= a):
            return 'slot overlaps the point'
        return None

    def snap(self, c):
        return elems(c, c.regs[11], c.regs[12]), elems(c, c.regs[13], c.regs[14])

    def P(self, c):
        t, n = c.regs[12], c.regs[14]
        if not (n < 64 and t == 1 << n):
            return 0
        return align_size(16 * t) + (TAB if t // 2 >= 256 else 0)

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 24

    def post(self, c, r):
        a, pk = c.regs[10], c.emu.peek
        v = mle_eval(*c.data)
        if (elems(c, c.regs[11], c.regs[12]), elems(c, c.regs[13], c.regs[14])) != c.data:
            return 'table or point changed'
        if v is None:
            if pk(a) != 1:
                return 'tag %d, want Err' % pk(a)
            bound = 0 if 'mle-ret-errword' in MUT else ERR_VARIANTS
            return None if pk(a + 8) < bound else 'Err word %d names no VerifierError variant' % pk(a + 8)
        return None if (pk(a), pk(a + 8), pk(a + 16)) == (0, v[0], v[1]) else 'Ok value differs'

    def site(self, c):
        ok = self.P(c) != 0
        return 'slot %s, mle %s, point %s, %s' % (c.region(c.regs[10], 24), c.region(c.regs[11], 16 * c.regs[12]),
                                                  c.region(c.regs[13], 16 * c.regs[14]), 'sizes ok' if ok else 'Err')


ALL = {'stack_offsets': [StackOffsetsC()], 'powers': [PowersC()], 'eq_above': [EqAboveC()],
       'eq_kernel': [EqKernelC()], 'mle_e': [MultilinearEvalEC()]}

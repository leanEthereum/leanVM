# Wave B2's contracts (`Rv64mcFaithful/ProofF/Bus/`, `ProofF/Drop/DropGlueBusDefs.lean`, `ProofF/Bytecode/Evaluate/`):
# `from_elem::<Form>` (`FromElemFormC`), `from_elem::<Vec<Form>>` (`FromElemFormsC`), `bus_layout` (`BusLayoutC`),
# closure 2 (`FrameworkC`), `from_iter` with closure 3 (`SelectorsC`), the drops of `Vec<ColumnClaim>`, `BusLayout`
# and the sides' iterator (`DropVecColumnClaimC`, `DropBusLayoutC`, `DropSidesC`), `Bytecode::evaluate`
# (`EvaluateC`), `table_sumcheck` (`TableSumcheckC`). Each `pre` is the Lean `Pre`, each `post` the Lean `Post`
# against a Python reference of the Model function; `table_sumcheck`'s reference is structural (its value needs the
# transcript's Model): the rows' shape, the points prefixes of one point, the evaluations as wide as each table, the
# transcript's proof kept. `MUT`: `b2-layout-swap` swaps framework and tables in `bus_layout`'s reference,
# `b2-framework-nobs` drops `bytecode_share`, `b2-selector-flip` flips the selector bits, `b2-eval-low` splits the
# point one coordinate lower, `b2-forms-n` asks one row fewer, `b2-drop-noptr` leaves the claims' points out of the
# drop's blocks, `b2-bl-first` leaves `tables`' buffer out of `BusLayout`'s, `b2-sides-all` counts the tuples before
# `start` too, `b2-ts-rows` asks one row more, `b2-layout-P0` charges no peak, `b2-fe-cap` expects a capacity of four, `b2-ts-width` expects each table one
# column wider, `b2-cap-off` expects each placement vector one slot more capacity, `b2-terms-cap`
# expects the last row's terms capacities zero, as the clones', `b2-eval-cap` each row's evaluations one more,
# `b2-ts-apart` drops `TableSumcheckPre`'s heights-apart-from-the-transcript conjunct.
# `capture.py --bound` runs `TsBound`, the bound-carrying twin of `table_sumcheck`: `ts-bound-align0` also charges
# `alignSize 0 = 16` at each allocation the code skips for a zero size (the parts' stops before `2bbe759086`), and
# `ts-bound-low` charges each callee with a drift 16 less (the drift check must flag it).
from contracts.common import Contract, MUT, STACKTOP, BOT, TOP, stop_exact, stop_fail, read_ok, in_window
from contracts.field import e_mul
from llff import align_size

ONE, ZERO = (1, 0), (0, 0)
GEN, SEP_BYTECODE = (2, 0), (4, 0)


def e_add(a, b):
    return (a[0] ^ b[0], a[1] ^ b[1])


def em(a, b):
    return e_mul(a[0], a[1], b[0], b[1])


def dot(xs, ys):
    if len(xs) != len(ys):
        return None
    acc = ZERO
    for x, y in zip(xs, ys):
        acc = e_add(acc, em(x, y))
    return acc


def alloc_p(n):
    return 0 if n == 0 else align_size(n)


def in_live(c, a, n, excl=()):
    for p, (s, _) in c.cap.live.items():
        if (p, s) not in excl and p <= a and a + n <= p + s:
            return True
    return False


def on_caller_stack(c, a, n):
    return c.sp <= a and a + n <= STACKTOP


def readable(c, a, n):
    """`ReadAtH`: 8-aligned, on the caller's stack or inside a block in use."""
    return a % 8 == 0 and (n == 0 or on_caller_stack(c, a, n) or in_live(c, a, n))


def kept(c, a, n):
    """`KeptH` with nothing owned: no byte in the callee's write set (its stack, the allocator's static, a free heap
    byte); here: on the caller's stack, outside the heap and the static, or inside a block in use."""
    if n == 0:
        return True
    if on_caller_stack(c, a, n):
        return True
    if in_live(c, a, n):
        return True
    return (a + n <= BOT or TOP <= a) and (a + n <= 0xa0002008 or 0xa0002008 + 48 <= a) and \
        (a + n <= 0xb0000000 or c.sp <= a)


def words(c, a, n):
    return [c.emu.peek(a + 8 * k) for k in range(n)]


def es(c, a, n):
    w = words(c, a, 2 * n) if n <= 1 << 20 else []
    return [(w[2 * k], w[2 * k + 1]) for k in range(n)]


def evec(c, a):
    cap, ptr, ln = words(c, a, 3)
    return cap, ptr, ln, es(c, ptr, ln)


def buf(cap, ptr, sz):
    return [] if cap == 0 else [(ptr, align_size(sz * cap))]


def block_live(c, b):
    return b in [(p, s) for p, (s, _) in c.cap.live.items()]


def form_terms(c, a):
    ptr, ln = c.emu.peek(a + 8), c.emu.peek(a + 16)
    out = []
    for k in range(ln):
        t = ptr + 40 * k
        mp, ml = c.emu.peek(t + 8), c.emu.peek(t + 16)
        out.append((words(c, mp, ml), (c.emu.peek(t + 24), c.emu.peek(t + 32))))
    return out


def forms_blocks(c, a):
    """`FormsAtH`'s blocks: the buffer, then each form's terms' buffer and monomials'."""
    cap, ptr, ln = words(c, a, 3)
    bs = buf(cap, ptr, 24)
    for k in range(ln):
        f = ptr + 24 * k
        fc, fp, fl = words(c, f, 3)
        bs += buf(fc, fp, 40)
        for j in range(fl):
            t = fp + 40 * j
            bs += buf(c.emu.peek(t), c.emu.peek(t + 8), 8)
    return bs


def stop_room(c, x, P):
    return stop_exact(c, x, P, False)


class FromElemFormC(Contract):
    """`from_elem::<Form>` (`vec![Form::default(); 3]`)."""
    name = 'FromElemFormC'
    modules = ('Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal',)
    shape = 'alloc'
    stops = True

    def pre(self, c):
        a0, a1 = c.regs[10], c.regs[11]
        if not (on_caller_stack(c, a0, 24) and a0 % 8 == 0 and on_caller_stack(c, a1, 24) and a1 % 8 == 0):
            return 'slots'
        if not (a0 + 24 <= a1 or a1 + 24 <= a0):
            return 'overlap'
        if c.emu.peek(a1 + 16) != 0:
            return 'element has a term'
        if not all(block_live(c, b) for b in buf(c.emu.peek(a1), c.emu.peek(a1 + 8), 40)):
            return 'element blocks'
        return None

    def snap(self, c):
        return words(c, c.regs[11], 3)

    def post(self, c, r):
        cap, ptr, ln = words(c, c.regs[10], 3)
        if (cap, ln) != ((4, 3) if 'b2-fe-cap' in MUT else (3, 3)):
            return 'header'
        fs = [words(c, ptr + 24 * k, 3) for k in range(3)]
        if any(f[2] != 0 or f[0] != 0 for f in fs[:2]) or fs[2] != c.data:
            return 'forms differ'
        return None

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 24

    def P(self, c):
        return align_size(72)

    D = P

    def bufs(self, c, r):
        return [(c.emu.peek(c.regs[10] + 8), align_size(72))]

    def stop(self, c, x, mem):
        return stop_room(c, x, self.P(c))


class FromElemFormsC(Contract):
    """`from_elem::<Vec<Form>>` (`vec![row; n]`): the element at `a1` consumed."""
    name = 'FromElemFormsC'
    modules = ('Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal',)
    shape = 'alloc'
    stops = True

    def pre(self, c):
        a0, a1, n = c.regs[10], c.regs[11], c.regs[12]
        if not (on_caller_stack(c, a0, 24) and a0 % 8 == 0 and on_caller_stack(c, a1, 24) and a1 % 8 == 0):
            return 'slots'
        if not (a0 + 24 <= a1 or a1 + 24 <= a0):
            return 'overlap'
        cap, ptr, ln = words(c, a1, 3)
        if ln > cap or any(c.emu.peek(ptr + 24 * k + 16) != 0 for k in range(ln)):
            return 'a form with a term'
        be = forms_blocks(c, a1)
        if len(set(be)) != len(be) or not all(block_live(c, b) for b in be):
            return 'element blocks'
        if 24 * n > (1 << 63) - 1:
            return 'n'
        return None

    def snap(self, c):
        a1 = c.regs[11]
        k, eptr = c.emu.peek(a1 + 16), c.emu.peek(a1 + 8)
        return forms_blocks(c, a1), k, c.emu.peek(a1), [c.emu.peek(eptr + 24 * i) for i in range(k)]

    def own(self, c):
        return c.data[0] if c.data else []

    def post(self, c, r):
        be, k, ecap, tcaps = c.data
        n = c.regs[12] - (1 if 'b2-forms-n' in MUT else 0)
        cap, ptr, ln = words(c, c.regs[10], 3)
        if ln != n or cap != n:
            return 'rows %d capacity %d, want %d' % (ln, cap, n)
        for j in range(ln):
            fc, fp, fl = words(c, ptr + 24 * j, 3)
            if fl != k or fc < fl or any(c.emu.peek(fp + 24 * i + 16) != 0 for i in range(fl)):
                return 'row %d differs' % j
            if fc != (ecap if j + 1 == n else k):
                return 'row %d capacity %d' % (j, fc)
            last = j + 1 == n and 'b2-terms-cap' not in MUT
            if [c.emu.peek(fp + 24 * i) for i in range(fl)] != (tcaps if last else [0] * fl):
                return 'row %d terms capacities' % j
        if n == 0 and cap != 0:
            return 'n = 0 with a buffer'
        if n != 0:
            bs = forms_blocks(c, ptr + 24 * (n - 1))
            if sorted(bs) != sorted(be):
                return 'the last row does not own the element blocks'
        return None

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 24

    def _p(self, c):
        n, k = c.regs[12], (c.data[1] if c.data else 0)
        return 0 if n == 0 else align_size(24 * n) + (n - 1) * (0 if k == 0 else align_size(24 * k))

    def P(self, c):
        return self._p(c)

    def D(self, c):
        return self._p(c)

    def bufs(self, c, r):
        n = c.regs[12]
        if n == 0:
            return []
        cap, ptr, ln = words(c, c.regs[10], 3)
        out = buf(cap, ptr, 24)
        for j in range(n - 1):
            fc, fp, fl = words(c, ptr + 24 * j, 3)
            out += buf(fc, fp, 24)
        return out

    def stop(self, c, x, mem):
        return stop_room(c, x, self._p(c))


def stack_offsets(sizes):
    offsets, total = [0] * len(sizes), 0
    for size in range(max(sizes, default=0), -1, -1):
        for i, b in enumerate(sizes):
            if b == size:
                offsets[i] = total
                total += 1 << size
    t = total & ((1 << 64) - 1)
    return offsets, (0 if t <= 1 else (t - 1).bit_length())


class BusLayoutC(Contract):
    """`bus_layout(framework_log_rows, blocks)` (`busLayoutRust`)."""
    name = 'BusLayoutC'
    modules = ('Verifier.Bus.BusLayout',)
    shape = 'alloc'
    stops = True

    def pre(self, c):
        a0, a1, a2, a3, a4 = c.regs[10:15]
        if not (on_caller_stack(c, a0, 56) and a0 % 8 == 0):
            return 'slot'
        if a2 and not (a1 % 8 == 0 and in_window(a1, 8 * a2) and kept(c, a1, 8 * a2)):
            return 'sizes'
        if a4 and not (a3 % 8 == 0 and kept(c, a3, 48 * a4)):
            return 'blocks'
        if a4 and not read_ok(c.sp, a3, 48 * a4):
            return 'blocks not readable (review R1-2)'
        if 16 * (a2 + a4) > (1 << 63) - 1:
            return 'count'
        return None

    def snap(self, c):
        a1, a2, a3, a4 = c.regs[11:15]
        return words(c, a1, a2), [c.emu.peek(a3 + 48 * k + 24) for k in range(a4)]

    def post(self, c, r):
        fl, lr = c.data
        sizes = fl + lr
        offs, depth = stack_offsets(sizes)
        pls = list(zip(sizes, offs))
        fw, tb = pls[:len(fl)], pls[len(fl):]
        if 'b2-layout-swap' in MUT:
            fw, tb = tb, fw
        a0 = c.regs[10]
        for off, want, wcap in ((0, fw, len(sizes)), (24, tb, len(lr))):
            cap, ptr, ln = words(c, a0 + off, 3)
            got = [tuple(words(c, ptr + 16 * k, 2)) for k in range(ln)]
            if ln != len(want) or cap < ln or got != want:
                return 'placements at %d differ' % off
            if cap != wcap + (1 if 'b2-cap-off' in MUT else 0):
                return 'placements at %d: capacity %d, want %d' % (off, cap, wcap)
        if c.emu.peek(a0 + 48) != depth:
            return 'depth'
        return None

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 56

    def P(self, c):
        if 'b2-layout-P0' in MUT:
            return 0
        n, k = c.regs[12] + c.regs[14], c.regs[12]
        return alloc_p(8 * n) + (0 if n == 0 else align_size(8 * n)) + alloc_p(16 * n) + alloc_p(16 * (n - k))

    D = P

    def bufs(self, c, r):
        a0 = c.regs[10]
        return buf(c.emu.peek(a0), c.emu.peek(a0 + 8), 16) + buf(c.emu.peek(a0 + 24), c.emu.peek(a0 + 32), 16)

    def stop(self, c, x, mem):
        return stop_room(c, x, self.P(c))


class FrameworkC(Contract):
    """`verify_bus_balance::{closure#2}` (`frameworkRust`): panics where `weights` has fewer than five."""
    name = 'FrameworkC'
    modules = ('Verifier.Bus.VerifyBusBalance.Closure2',)
    shape = 'alloc'
    stops = True

    def pre(self, c):
        a0, a1 = c.regs[10], c.regs[11]
        if not (on_caller_stack(c, a0, 24) and a0 % 8 == 0 and on_caller_stack(c, a1, 40) and a1 % 8 == 0):
            return 'slots'
        if not (a0 + 24 <= a1 or a1 + 40 <= a0):
            return 'overlap'
        cw = words(c, a1, 5)
        for k in (0, 2):
            if not readable(c, cw[k], 24):
                return 'vec %d' % k
            cap, ptr, ln = words(c, cw[k], 3)
            if ln > cap or not all(block_live(c, b) and b[0] % 8 == 0 for b in buf(cap, ptr, 16)):
                return 'vec %d blocks' % k
        if c.emu.peek(cw[2] + 16) < 2:
            return 'memory short'
        for k in (1, 3, 4):
            if not readable(c, cw[k], 16):
                return 'E %d' % k
        return None

    def snap(self, c):
        cw = words(c, c.regs[11], 5)
        return evec(c, cw[0])[3], evec(c, cw[2])[3], [tuple(words(c, cw[k], 2)) for k in (1, 3, 4)]

    def ref(self, c):
        ws, mem, (mi, bi, bsh) = c.data
        x = c.regs
        pc, mc, bc = (x[12], x[13]), (x[14], x[15]), (x[16], x[17])
        a = dot(ws[:3], [ONE, pc, ONE])
        b = dot(ws[:5], [GEN, mi, mc, mem[0], mem[1]])
        d = dot(ws[:3], [SEP_BYTECODE, bi, bc])
        if a is None or b is None or d is None:
            return None
        return [a, b, d if 'b2-framework-nobs' in MUT else e_add(d, bsh)]

    def post(self, c, r):
        want = self.ref(c)
        if want is None:
            return 'returned where the Model fails'
        cap, ptr, ln, got = evec(c, c.regs[10])
        if cap != 3:
            return 'capacity %d, want 3' % cap
        return None if got == want and cap >= ln else 'fingerprints differ'

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 24

    def P(self, c):
        return align_size(48)

    D = P

    def bufs(self, c, r):
        return buf(c.emu.peek(c.regs[10]), c.emu.peek(c.regs[10] + 8), 16)

    def stop(self, c, x, mem):
        return stop_exact(c, x, self.P(c), c.data is not None and self.ref(c) is None)


def eq_above(pl, pt):
    v, idx = pl
    sel = idx >> (v % 64) if v < 64 else 0
    n = len(pt) - v
    bits = [((sel >> b) & 1 if b < 64 else 0, 0) for b in range(n)]
    if 'b2-selector-flip' in MUT:
        bits = [(1 - x[0], 0) for x in bits]
    acc = ONE
    for x, y in zip(bits, pt[v:]):
        acc = em(acc, e_add(e_add(ONE, x), y))
    return acc


def eq_above_p(d):
    return 0 if d == 0 else align_size(16 * d)


class SelectorsC(Contract):
    """`from_iter` with closure 3: `placements.iter().map(|p| p.eq_above(&point)).collect()`."""
    name = 'SelectorsC'
    modules = ('Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH0a73a2e7.FromIter',)
    shape = 'alloc'
    stops = True

    def pre(self, c):
        a0, a1 = c.regs[10], c.regs[11]
        if not (on_caller_stack(c, a0, 24) and a0 % 8 == 0 and on_caller_stack(c, a1, 24) and a1 % 8 == 0):
            return 'slots'
        if not (a0 + 24 <= a1 or a1 + 24 <= a0):
            return 'overlap'
        s, e, pr = words(c, a1, 3)
        if e < s or (e - s) % 16:
            return 'range'
        if e > s and not (s % 8 == 0 and read_ok(c.sp, s, e - s) and kept(c, s, e - s)):
            return 'placements'
        if not readable(c, pr, 24):
            return '&point'
        pp, pn = c.emu.peek(pr + 8), c.emu.peek(pr + 16)
        if pn and not (pp % 8 == 0 and in_window(pp, 16 * pn) and kept(c, pp, 16 * pn)):
            return 'point'
        if any(c.emu.peek(s + 16 * k) > pn for k in range((e - s) // 16)):
            return 'variables past the point'
        return None

    def snap(self, c):
        s, e, pr = words(c, c.regs[11], 3)
        pls = [tuple(words(c, s + 16 * k, 2)) for k in range((e - s) // 16)]
        return pls, es(c, c.emu.peek(pr + 8), c.emu.peek(pr + 16))

    def post(self, c, r):
        pls, pt = c.data
        cap, ptr, ln, got = evec(c, c.regs[10])
        if cap != len(pls):
            return 'capacity %d, want %d' % (cap, len(pls))
        return None if got == [eq_above(pl, pt) for pl in pls] and cap >= ln else 'selectors differ'

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 24

    def P(self, c):
        n = 16 * len(c.data[0]) if c.data else 0
        return 0 if n == 0 else alloc_p(n) + eq_above_p(len(c.data[1]))

    def D(self, c):
        return alloc_p(16 * len(c.data[0])) if c.data else 0

    def bufs(self, c, r):
        return buf(c.emu.peek(c.regs[10]), c.emu.peek(c.regs[10] + 8), 16)

    def stop(self, c, x, mem):
        return stop_room(c, x, self.P(c))


def hdr_ok(c, a, n, B):
    return a % 8 == 0 and (on_caller_stack(c, a, n) or in_live(c, a, n, excl=B))


class DropVecColumnClaimC(Contract):
    """`drop_glue::<Vec<ColumnClaim>>`: each claim's point buffer, then the buffer."""
    name = 'DropVecColumnClaimC'
    modules = ('Core.Ptr.DropGlueVecColumnClaim',)
    shape = 'consume'

    def blocks(self, c):
        a = c.regs[10]
        cap, ptr, ln = words(c, a, 3)
        out = []
        if 'b2-drop-noptr' not in MUT:
            for k in range(ln):
                out += buf(c.emu.peek(ptr + 48 * k), c.emu.peek(ptr + 48 * k + 8), 16)
        return out + buf(cap, ptr, 48)

    def pre(self, c):
        cap, ptr, ln = words(c, c.regs[10], 3)
        B = self.blocks(c)
        if not hdr_ok(c, c.regs[10], 24, B):
            return 'header'
        if ln > cap or len(set(B)) != len(B) or not all(block_live(c, b) for b in B):
            return 'blocks'
        return None

    def snap(self, c):
        return self.blocks(c)

    def own(self, c):
        return c.data or []


class DropBusLayoutC(Contract):
    """`drop_glue::<BusLayout>`: `framework`'s buffer, then `tables`'."""
    name = 'DropBusLayoutC'
    modules = ('Core.Ptr.DropGlueBusLayout',)
    shape = 'consume'

    def blocks(self, c):
        a = c.regs[10]
        tb = [] if 'b2-bl-first' in MUT else buf(c.emu.peek(a + 24), c.emu.peek(a + 32), 16)
        return buf(c.emu.peek(a), c.emu.peek(a + 8), 16) + tb

    def pre(self, c):
        B = self.blocks(c)
        if not hdr_ok(c, c.regs[10], 56, B):
            return 'header'
        if len(set(B)) != len(B) or not all(block_live(c, b) for b in B):
            return 'blocks'
        return None

    def snap(self, c):
        return self.blocks(c)

    def own(self, c):
        return c.data or []


class DropSidesC(Contract):
    """`drop_glue::<Enumerate<IntoIter<Side, 3>>>`: the remaining tuples' `Vec<E>` buffers."""
    name = 'DropSidesC'
    modules = ('Core.Ptr.DropGlueEnumerateIntoIteHf1b15719',)
    shape = 'consume'

    def blocks(self, c):
        a = c.regs[10]
        s, e = c.emu.peek(a), c.emu.peek(a + 8)
        out = []
        for k in range(0 if 'b2-sides-all' in MUT else s, min(e, 3)):
            t = a + 16 + 80 * k
            out += buf(c.emu.peek(t), c.emu.peek(t + 8), 16)
        return out

    def pre(self, c):
        a = c.regs[10]
        s, e = c.emu.peek(a), c.emu.peek(a + 8)
        if not (s <= e <= 3):
            return 'range'
        B = self.blocks(c)
        if not hdr_ok(c, a, 256, B):
            return 'iterator'
        if len(set(B)) != len(B) or not all(block_live(c, b) for b in B):
            return 'blocks'
        return None

    def snap(self, c):
        return self.blocks(c)

    def own(self, c):
        return c.data or []

    def site(self, c):
        a = c.regs[10]
        return 'start %d end %d' % (c.emu.peek(a), c.emu.peek(a + 8))


def eq_kernel(pt):
    out = [ONE]
    for r in pt:
        out = [em(x, e_add(ONE, r)) for x in out] + [em(x, r) for x in out]
    return out


def eq_kernel_p(n):
    return align_size(16 * 2 ** n) + (align_size(16 * 1408) if n >= 9 else 0)


def bytecode_at(c, a):
    """The bytecode at `a`: `len`, and each block's members `(word, positions)`."""
    ln, bp, nb = c.emu.peek(a + 24), c.emu.peek(a + 8), c.emu.peek(a + 16)
    blocks, bbs = [], buf(c.emu.peek(a), bp, 24)
    for k in range(nb):
        h = bp + 24 * k
        mc, mp, ml = words(c, h, 3)
        bbs += buf(mc, mp, 32)
        ms = []
        for j in range(ml):
            m = mp + 32 * j
            w, pc, pp, pl = words(c, m, 4)
            bbs += buf(pc, pp, 2)
            ps = [(c.emu.peek((pp + 2 * i) // 8 * 8) >> (8 * ((pp + 2 * i) % 8))) & 0xffff for i in range(pl)]
            ms.append((w, ps))
        blocks.append(ms)
    return ln, blocks, bbs


def evaluate_ref(ln, blocks, pt):
    n = len(pt)
    if not (n < 64 and ln == 1 << n):
        return 'err', None
    lo = min(n, 14) - (1 if 'b2-eval-low' in MUT and n else 0)
    lw, hw = eq_kernel(pt[:lo]), eq_kernel(pt[lo:])
    acc = ZERO
    for blk, w in zip(blocks, hw):
        bv = ZERO
        for word, ps in blk:
            if any(p >= len(lw) for p in ps):
                return 'panic', None
            s = ZERO
            for p in ps:
                s = e_add(s, lw[p])
            bv = e_add(bv, em(s, (word, 0)))
        acc = e_add(acc, em(w, bv))
    return 'ok', acc


class EvaluateC(Contract):
    """`Bytecode::evaluate(&self, point)` (`evaluateRust`), scoped; panics at an out-of-range position."""
    name = 'EvaluateC'
    modules = ('Verifier.Bytecode.Bytecode.Evaluate',)
    shape = 'scoped'
    stops = True

    def pre(self, c):
        a0, a1, a2, n = c.regs[10:14]
        if not (a0 % 8 == 0 and (on_caller_stack(c, a0, 24) or in_live(c, a0, 24))):
            return 'slot'
        if not readable(c, a1, 64):
            return 'bytecode header'
        ln, blocks, bbs = bytecode_at(c, a1)
        # `bc.len < 2 ^ 64` holds of the header word `ln`; `evaluate_len_cex` is the state the Lean conjunct excludes
        if not ln < 1 << 64:
            return 'bytecode len'
        if not all(block_live(c, b) and b[0] % 8 == 0 for b in bbs):
            return 'bytecode blocks'
        if n and not (a2 % 8 == 0 and in_window(a2, 16 * n) and kept(c, a2, 16 * n)):
            return 'point'
        return None

    def snap(self, c):
        ln, blocks, _ = bytecode_at(c, c.regs[11])
        return ln, blocks, es(c, c.regs[12], c.regs[13])

    def post(self, c, r):
        kind, v = evaluate_ref(*c.data)
        a0 = c.regs[10]
        if kind == 'panic':
            return 'returned where it panics'
        if kind == 'err':
            return None if c.emu.peek(a0) == 1 and c.emu.peek(a0 + 8) < 31 else 'Err differs'
        return None if c.emu.peek(a0) == 0 and tuple(words(c, a0 + 8, 2)) == v else 'value differs'

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 24

    def P(self, c):
        ln, n = c.data[0], len(c.data[2])
        if not (n < 64 and ln == 1 << n):
            return 0
        lo = min(n, 14)
        return eq_kernel_p(lo) + eq_kernel_p(n - lo)

    def stop(self, c, x, mem):
        return stop_exact(c, x, self.P(c), evaluate_ref(*c.data)[0] == 'panic')

    def site(self, c):
        return 'k %d' % c.regs[13]


N_CONSTRAINTS = [0, 0, 0, 0, 2, 0]
TABLE_WIDTHS = [13, 13, 7, 14, 14, 92]
WIDTH_SEEN = {}


class TableSumcheckC(Contract):
    """`table_sumcheck` (`tableSumcheckRust`), structural post (see the module's header)."""
    name = 'TableSumcheckC'
    modules = ('Verifier.Bus.TableSumcheck',)
    shape = 'alloc'
    stops = True

    def args(self, c):
        x, sp = c.regs, c.sp
        st = words(c, sp, 4)
        return dict(slot=x[10], tp=x[11], tn=x[12], hp=x[13], hn=x[14], fp=x[15], fn=x[16], cp=x[17], cn=x[28],
                    pp=x[29], pn=x[30], ep=x[31], en=st[0], tr=st[3])

    def pre(self, c):
        a = self.args(c)
        if not c.sp + 32 <= STACKTOP:
            return 'stack words past the top (review R1-1)'
        if not (a['slot'] % 8 == 0 and (on_caller_stack(c, a['slot'], 24) or in_live(c, a['slot'], 24))):
            return 'slot'
        tr = a['tr']
        if not (tr % 8 == 0 and (on_caller_stack(c, tr, 360) or in_live(c, tr, 360))):
            return 'transcript'
        if a['slot'] < tr + 360 and tr < a['slot'] + 24:
            return 'slot and transcript'
        if a['tn'] and not (a['tp'] % 8 == 0 and kept(c, a['tp'], 80 * a['tn'])):
            return 'tables'
        if a['tn'] and not readable(c, a['tp'], 80 * a['tn']):
            return 'tables not ReadAtH (review R1-1)'
        ops = [c.emu.peek(a['tp'] + 80 * k + 72) for k in range(a['tn'])]
        if any(o >= 6 for o in ops):
            return 'opcode'
        hs = words(c, a['hp'], a['hn'])
        if a['hn'] and not (a['hp'] % 8 == 0 and kept(c, a['hp'], 8 * a['hn'])):
            return 'heights'
        if a['fn'] and not (a['fp'] % 8 == 0 and kept(c, a['fp'], 24 * a['fn'])):
            return 'forms'
        if a['fn'] and not readable(c, a['fp'], 24 * a['fn']):
            return 'forms not ReadAtH (review R1-1)'
        for k in range(a['fn']):
            if not all(block_live(c, b) and b[0] % 8 == 0 for b in forms_blocks(c, a['fp'] + 24 * k)):
                return 'form blocks'
        for p, n in ((a['cp'], a['cn']), (a['pp'], a['pn']), (a['ep'], a['en'])):
            if n and not (p % 8 == 0 and in_window(p, 16 * n) and kept(c, p, 16 * n)):
                return 'E slice'
        if not (len(hs) <= len(ops) and max(hs, default=0) <= a['en'] and
                sum(N_CONSTRAINTS[o] for o in ops) <= a['cn']):
            return 'layout bounds'
        tr = a['tr']

        def apart(p, n):
            return n == 0 or p + n <= tr or tr + 360 <= p
        if not apart(c.sp, 32):
            return 'stack words apart from the transcript'
        if not apart(a['tp'], 80 * a['tn']):
            return 'tables apart from the transcript'
        if not (apart(a['hp'], 8 * a['hn']) or 'b2-ts-apart' in MUT):
            return 'heights apart from the transcript'
        if not apart(a['fp'], 24 * a['fn']):
            return 'forms apart from the transcript'
        for k in range(a['fn']):
            if not all(apart(b[0], b[1]) for b in forms_blocks(c, a['fp'] + 24 * k)):
                return 'form blocks apart from the transcript'
        for nm, p, n in (('cps', a['cp'], a['cn']), ('fps', a['pp'], a['pn']), ('eqp', a['ep'], a['en'])):
            if not apart(p, 16 * n):
                return '%s apart from the transcript' % nm
        return None

    def snap(self, c):
        a = self.args(c)
        ops = [c.emu.peek(a['tp'] + 80 * k + 72) for k in range(a['tn'])]
        return a, ops, words(c, a['hp'], a['hn']), c.emu.peek(a['tr'] + 0x148)

    def stream(self, c):
        """The proof's stream and the transcript's cursor (`TranscriptAtH`: `proof` at 328, `stream_offset` at 336)."""
        q = c.emu.peek(c.data[0]['tr'] + 328)
        return es(c, c.emu.peek(q + 8), c.emu.peek(q + 16)), c.emu.peek(c.data[0]['tr'] + 336)

    def rows(self, c):
        cap, ptr, ln = words(c, c.regs[10], 3)
        out = []
        for k in range(ln):
            r = ptr + 48 * k
            out.append((evec(c, r), evec(c, r + 24)))
        return cap, ptr, ln, out

    def post(self, c, r):
        a, ops, hs, proof = c.data
        if c.emu.peek(a['tr'] + 0x148) != proof:
            return 'proof moved'
        if c.emu.peek(c.regs[10]) == (1 << 64) - 1:
            return None if c.emu.peek(c.regs[10] + 8) < 31 else 'Err payload %d' % c.emu.peek(c.regs[10] + 8)
        cap, ptr, ln, rows = self.rows(c)
        want = min(len(ops), len(hs)) + (1 if 'b2-ts-rows' in MUT else 0)
        if ln != want or cap < ln:
            return 'rows %d, want %d' % (ln, want)
        if cap != len(ops):
            return 'rows capacity %d, want %d' % (cap, len(ops))
        if any(row[0][0] != len(row[0][3]) for row in rows):
            return 'a row point capacity differs from its length'
        if any(row[1][0] != ((caps(len(row[1][3])) or [0])[-1] + (1 if 'b2-eval-cap' in MUT else 0)) for row in rows):
            return 'a row evaluations capacity differs from collectCap'
        pts = [row[0][3] for row in rows]
        full = max(pts, key=len, default=[])
        for k, row in enumerate(rows):
            if len(pts[k]) != hs[k] or pts[k] != full[:hs[k]]:
                return 'row %d point' % k
            w = len(row[1][3])
            if WIDTH_SEEN.setdefault(ops[k], w) != w:
                return 'row %d width' % k
            if w != TABLE_WIDTHS[ops[k]] + (1 if 'b2-ts-width' in MUT else 0):
                return 'row %d width %d, TABLE_WIDTHS says %d' % (k, w, TABLE_WIDTHS[ops[k]])
        stream, off = self.stream(c)
        cur = off - sum(len(row[1][3]) for row in rows)
        for k, row in enumerate(rows):
            w = len(row[1][3])
            if cur < 0 or row[1][3] != stream[cur:cur + w]:
                return 'row %d evaluations are not the stream at the cursor' % k
            cur += w
        return None

    def out(self, c, a):
        d = self.args(c)
        return d['slot'] <= a < d['slot'] + 24 or d['tr'] <= a < d['tr'] + 360

    def P(self, c):
        a, ops, hs, _ = c.data
        n = max(hs, default=0)
        widths = [WIDTH_SEEN.get(o, 1 << 12) for o in ops]
        sc = 0 if n == 0 else alloc_p(16 * n) + sum(align_size(16 * cc) for cc in caps(3)) + align_size(32) + \
            alloc_p(64)
        rows = sum(alloc_p(16 * h) + sum(align_size(16 * cc) for cc in caps(w)) for h, w in zip(hs, widths))
        fl = [c.emu.peek(a['fp'] + 24 * k + 16) for k in range(a['fn'])]
        terms = sum((align_size(32) if o == 4 else 0) + alloc_p(16 * f) for o, f in zip(ops, fl))
        return alloc_p(24 * n) + sc + alloc_p(16 * n) + alloc_p(16 * len(ops)) + alloc_p(48 * len(ops)) + rows + terms

    D = P

    def bufs(self, c, r):
        if c.emu.peek(c.regs[10]) == (1 << 64) - 1:
            return []
        cap, ptr, ln, rows = self.rows(c)
        out = buf(cap, ptr, 48)
        for (p, e) in rows:
            out += buf(p[0], p[1], 16) + buf(e[0], e[1], 16)
        return out

    def stop(self, c, x, mem):
        # The fixtures never reach a panic of `table_sumcheck`'s callees: a stop is checked against `Room` alone.
        return stop_room(c, x, self.P(c))

    def site(self, c):
        a = self.args(c)
        return 'tables %d heights %d forms %d' % (a['tn'], a['hn'], a['fn'])


def caps(n):
    """`collectCaps n`: 4, then doubling, up to the first at least `n`."""
    if n == 0:
        return []
    out, cc = [4], 4
    while cc < n:
        cc *= 2
        out.append(cc)
    return out


ALL = {'from_elem_form': [FromElemFormC()], 'from_elem_forms': [FromElemFormsC()], 'bus_layout': [BusLayoutC()],
       'framework': [FrameworkC()], 'selectors': [SelectorsC()], 'drop_claims': [DropVecColumnClaimC()],
       'drop_bus_layout': [DropBusLayoutC()], 'drop_sides': [DropSidesC()], 'evaluate': [EvaluateC()],
       'table_sumcheck': [TableSumcheckC()]}


# ---- the bound-carrying twin of `table_sumcheck` (`capture.py --bound`) ----
def collect_p(n):
    """`collectP n` (`Shared/Contracts/Transcript.lean`): every buffer of `next_scalars`' growth."""
    return sum(align_size(16 * cc) for cc in caps(n))


def sumcheck_p(count, rounds):
    """`sumcheckP count rounds` (`Shared/Contracts/Sumcheck.lean`)."""
    if rounds == 0:
        return 0
    return alloc_p(16 * rounds) + collect_p(count - 1) + align_size(32) + alloc_p(16 * count)


# Each direct callee's peak and drift as its Lean contract states them, from the entry's registers and memory
# (`Bus/TableSumcheck.lean`'s `total`): the allocator's `alignSize` of the request, `deallocate`'s none, `SumcheckC`'s
# `sumcheckP` and `allocP (16 |eqs|)`, `NextScalarsC`'s `collectP`, `ConstraintsC`'s `constraintsP`, and none for
# `memcpy`, `dot`, `Form::evaluate`, `clmul`.
TS_CHARGES = {
    'LinkedListAllocator.Hole.HoleList.AllocateFirstFit': lambda x, pk: (align_size(x[13]), align_size(x[13])),
    'LinkedListAllocator.Hole.HoleList.Deallocate': lambda x, pk: (0, 0),
    'Verifier.Transcript.Sumcheck': lambda x, pk: (sumcheck_p(x[14], x[16]), alloc_p(16 * x[16])),
    'Verifier.Transcript.Transcript.NextScalars': lambda x, pk: (collect_p(x[12]), collect_p(x[12])),
    'Verifier.Layout.Table.Constraints': lambda x, pk: ((align_size(32),) * 2 if pk(x[11] + 72) == 4 else (0, 0)),
    'Memcpy': lambda x, pk: (0, 0), 'Verifier.Multilinear.Dot': lambda x, pk: (0, 0),
    'Verifier.Layout.Form.Evaluate': lambda x, pk: (0, 0), 'Verifier.Field.Clmul': lambda x, pk: (0, 0)}


class TsBound:
    """The bound-carrying twin of `table_sumcheck`: from the entry's top `tau`, each direct callee is charged what
    its Lean contract charges (`TS_CHARGES`), never the run's spend, and the proof's bound is checked where the parts
    state a stop: at each callee's entry, the charges so far plus its peak at most `tableSumcheckP`; at the return,
    the charges at most its drift. A charge below the callee's observed drift (the top's rise, or the blocks it
    allocated and still holds) is an error: its contract's drift does not cover what the call left."""

    def enter(self, cap, f):
        m = cap.mods[f.fi]
        if m == 'Verifier.Bus.TableSumcheck':
            for c in f.cons or []:
                if c.con.name == 'TableSumcheckC' and c.pre_fail is None and c.data is not None:
                    a, ops, hs, _ = c.data
                    zeros = 0
                    if 'ts-bound-align0' in MUT:
                        n = max(hs, default=0)
                        fl = [cap.peek(a['fp'] + 24 * k + 16) for k in range(a['fn'])]
                        zeros = 2 * (n == 0) + 2 * (len(ops) == 0) + sum(h == 0 for h in hs) + sum(x == 0 for x in fl)
                    f.bst = [0, c.con.P(c), zeros]
                    cap.st['bound: table_sumcheck calls'] += 1
            return
        par = cap.stack[-2] if len(cap.stack) >= 2 else None
        if par is None or par.bst is None:
            return
        fn = TS_CHARGES.get(m)
        if fn is None:
            cap.err('bound: table_sumcheck calls %s, which has no charge' % m)
            return
        pk, dr = fn(f.regs, cap.peek)
        if 'ts-bound-low' in MUT and dr:
            dr -= 16
        if par.bst[0] + pk > par.bst[1]:
            cap.err('bound: %s\'s peak %d over table_sumcheck\'s P %d after %d charged' % (m, pk, par.bst[1],
                                                                                        par.bst[0]))
        f.bch = dr
        cap.st['bound: callee charges'] += 1

    def ret(self, cap, f):
        if f.bst is not None:
            s, P, z = f.bst
            if s + 16 * z > P:
                cap.err('bound: table_sumcheck charged %d%s, over its P %d' % (
                    s + 16 * z, ' (%d skipped allocations at alignSize 0)' % z if z else '', P))
            return
        if f.bch is None:
            return
        par = cap.stack[-1] if cap.stack else None
        if par is None or par.bst is None:
            return
        keep = sum(z for z, q in cap.live.values() if q >= f.seq0)
        seen = max(cap.hi - f.tau, keep, 0)
        if f.bch < seen:
            cap.err('bound: %s charged %d, below its observed drift %d' % (cap.mods[f.fi], f.bch, seen))
        par.bst[0] += f.bch


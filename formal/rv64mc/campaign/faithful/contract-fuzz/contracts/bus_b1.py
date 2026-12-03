# Wave B1's contracts (`Rv64mcFaithful/ProofF/Bus/`, `ProofF/Layout/`): `verify_bus_balance`'s closure 0 (`ClaimC`),
# `Vec<ColumnClaim>::from([_; 2])` (`ClaimsFromC`), `[usize; 2]::try_map` with closure 1 (`TryMapC`), `from_iter`
# with closure 5 (`ShiftedC`), `Table::constraints` (`ConstraintsC`), `Form::evaluate` (`FormEvalC`). Each `pre` is
# the Lean `Pre`, each `post` the Lean `Post` against a Python reference of the Model function (E's sum is the XOR of
# limbs, its product `field.e_mul`). `MUT`: `b1-claims-cap` expects another capacity than the `2` that `ClaimsFromPost`
# pins; `b1-claim-value` swaps the claim's value limbs in the reference,
# `b1-shift-nobeta` drops `beta` from the shifted fingerprints, `b1-trymap-swap` reverses `memory`, `b1-form-first` evaluates only the first term.
from contracts.common import Contract, MUT, STACKTOP, stop_exact, stop_fail
from contracts.field import e_mul
from llff import align_size

ONE = (1, 0)


def e_add(a, b):
    return (a[0] ^ b[0], a[1] ^ b[1])


def in_live(c, a, n):
    """`[a, a + n)` inside one block in use at entry."""
    for p, (s, _) in c.cap.live.items():
        if p <= a and a + n <= p + s:
            return True
    return False


def on_caller_stack(c, a, n):
    return c.sp <= a and a + n <= STACKTOP


def readable(c, a, n):
    return n == 0 or on_caller_stack(c, a, n) or in_live(c, a, n)


def words(c, a, n):
    return [c.emu.peek(a + 8 * k) for k in range(n)]


def evec(c, a):
    """A `Vec<E>` header at `a`: (cap, ptr, len, elements)."""
    cap, ptr, ln = words(c, a, 3)
    w = words(c, ptr, 2 * ln) if ln <= 1 << 16 else []
    return cap, ptr, ln, [(w[2 * k], w[2 * k + 1]) for k in range(ln)]


def vec_owned(c, a, sz):
    """The `Vec` at `a` with elements of `sz` bytes owns a block in use, or nothing (`cap = 0`)."""
    cap, ptr = c.emu.peek(a), c.emu.peek(a + 8)
    return cap == 0 or (ptr, align_size(sz * cap)) in [(p, s) for p, (s, _) in c.cap.live.items()]


def buf(r_cap, r_ptr, sz):
    return [] if r_cap == 0 else [(r_ptr, align_size(sz * r_cap))]


def claim_at(c, a):
    cap, ptr, ln, es = evec(c, a)
    return dict(cap=cap, ptr=ptr, len=ln, point=es, column=c.emu.peek(a + 24),
                value=(c.emu.peek(a + 32), c.emu.peek(a + 40)))


class ClaimC(Contract):
    """`verify_bus_balance::{closure#0}`: `ColumnClaim { column: a1, point: [a2; a3].to_vec(), value: (a4, a5) }` at
    `a0` (48 bytes on the caller's stack); the point inside a block in use, or empty."""
    name = 'ClaimC'
    modules = ('Verifier.Bus.VerifyBusBalance.Closure0',)
    shape = 'alloc'
    stops = True

    def pre(self, c):
        a0, a2, n = c.regs[10], c.regs[12], c.regs[13]
        if not (on_caller_stack(c, a0, 48) and a0 % 8 == 0):
            return 'slot'
        if n and not (a2 % 8 == 0 and in_live(c, a2, 16 * n)):
            return 'point'
        return None

    def snap(self, c):
        a2, n = c.regs[12], c.regs[13]
        w = words(c, a2, 2 * n)
        return [(w[2 * k], w[2 * k + 1]) for k in range(n)]

    def post(self, c, r):
        a0, n = c.regs[10], c.regs[13]
        got = claim_at(c, a0)
        val = (c.regs[14], c.regs[15])
        if 'b1-claim-value' in MUT:
            val = val[::-1]
        if got['len'] != n or got['cap'] < n or got['point'] != c.data:
            return 'point differs'
        if got['column'] != c.regs[11] or got['value'] != val:
            return 'column or value differs'
        return None

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 48

    def P(self, c):
        n = c.regs[13]
        return 0 if n == 0 else align_size(16 * n)

    D = P

    def bufs(self, c, r):
        a0 = c.regs[10]
        return buf(c.emu.peek(a0), c.emu.peek(a0 + 8), 16)

    def stop(self, c, x, mem):
        return stop_exact(c, x, self.P(c), False)


class ClaimsFromC(Contract):
    """`<Vec<ColumnClaim> as From<[ColumnClaim; 2]>>::from`: the two claims at `a1` (96 bytes on the caller's stack,
    their point buffers in use) moved into a new `Vec` of capacity 2 at `a0` (24 bytes on the caller's stack)."""
    name = 'ClaimsFromC'
    modules = ('Alloc.Vec.VecColumnClaim.AsFromArrColumnClaimN2.From',)
    shape = 'alloc'
    stops = True

    def pre(self, c):
        a0, a1 = c.regs[10], c.regs[11]
        if not (on_caller_stack(c, a0, 24) and a0 % 8 == 0 and on_caller_stack(c, a1, 96) and a1 % 8 == 0):
            return 'slots'
        if not (a0 + 24 <= a1 or a1 + 96 <= a0):
            return 'overlap'
        if not (vec_owned(c, a1, 16) and vec_owned(c, a1 + 48, 16)):
            return 'point buffers'
        return None

    def snap(self, c):
        return words(c, c.regs[11], 12)

    def post(self, c, r):
        a0 = c.regs[10]
        cap, ptr, ln = words(c, a0, 3)
        if 'b1-claims-cap' in MUT:
            cap -= 1
        if cap != 2:
            return 'capacity'
        if ln != 2 or words(c, ptr, 12) != c.data:
            return 'vec differs'
        return None

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 24

    def P(self, c):
        return align_size(96)

    D = P

    def bufs(self, c, r):
        a0 = c.regs[10]
        return buf(c.emu.peek(a0), c.emu.peek(a0 + 8), 48)

    def stop(self, c, x, mem):
        return stop_exact(c, x, self.P(c), False)


class TryMapC(Contract):
    """`[a1, a2].map(|column| claim(column, memory_low, memory[column]))` (`try_map` with closure 1): the closure's
    captures at `a3` (`memory_low`'s pointer and length at 8 and 16, `&memory` at 24); two claims at `a0` (96 bytes
    on the caller's stack). Panics (`a0 = 2`) where a column is past `memory`'s length (`Fail`)."""
    name = 'TryMapC'
    modules = ('Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3',)
    shape = 'alloc'
    stops = True

    def pre(self, c):
        a0, a3 = c.regs[10], c.regs[13]
        if not (on_caller_stack(c, a0, 96) and a0 % 8 == 0 and on_caller_stack(c, a3, 32) and a3 % 8 == 0):
            return 'slots'
        lp, n, mref = c.emu.peek(a3 + 8), c.emu.peek(a3 + 16), c.emu.peek(a3 + 24)
        if n and not (lp % 8 == 0 and in_live(c, lp, 16 * n)):
            return 'low'
        if not (mref % 8 == 0 and on_caller_stack(c, mref, 24) and vec_owned(c, mref, 16)):
            return 'memory'
        if not ((a0 + 96 <= a3 or a3 + 32 <= a0) and (a0 + 96 <= mref or mref + 24 <= a0)):
            return 'overlap'
        return None

    def snap(self, c):
        a3 = c.regs[13]
        lp, n, mref = c.emu.peek(a3 + 8), c.emu.peek(a3 + 16), c.emu.peek(a3 + 24)
        w = words(c, lp, 2 * n)
        low = [(w[2 * k], w[2 * k + 1]) for k in range(n)]
        return low, evec(c, mref)[3]

    def post(self, c, r):
        low, mem = c.data
        a0 = c.regs[10]
        if 'b1-trymap-swap' in MUT:
            mem = mem[::-1]
        for k, col in enumerate((c.regs[11], c.regs[12])):
            if col >= len(mem):
                return 'returned where the Model fails'
            got = claim_at(c, a0 + 48 * k)
            if got['len'] != len(low) or got['cap'] < len(low) or got['point'] != low:
                return 'claim %d point differs' % k
            if got['column'] != col or got['value'] != mem[col]:
                return 'claim %d column or value differs' % k
        return None

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 96

    def P(self, c):
        n = c.emu.peek(c.regs[13] + 16)
        return 0 if n == 0 else 2 * align_size(16 * n)

    D = P

    def bufs(self, c, r):
        a0 = c.regs[10]
        return buf(c.emu.peek(a0), c.emu.peek(a0 + 8), 16) + buf(c.emu.peek(a0 + 48), c.emu.peek(a0 + 56), 16)

    def stop(self, c, x, mem):
        mem_ = c.data[1] if c.data else []
        fail = not (c.regs[11] < len(mem_) and c.regs[12] < len(mem_))
        return stop_exact(c, x, self.P(c), fail)


class ShiftedC(Contract):
    """`framework_fingerprints.iter().map(|&f| side_beta + f).collect::<Vec<E>>()` (`from_iter` with closure 5): the
    iterator at `a1` (`start`, `end`, `&beta`, on the caller's stack); the `Vec<E>` at `a0` (24 bytes on the caller's
    stack); the slice and `beta` on the caller's stack or inside a block in use."""
    name = 'ShiftedC'
    modules = ('Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapHe708b3b5.FromIter',)
    shape = 'alloc'
    stops = True

    def pre(self, c):
        a0, a1 = c.regs[10], c.regs[11]
        if not (on_caller_stack(c, a0, 24) and a0 % 8 == 0 and on_caller_stack(c, a1, 24) and a1 % 8 == 0):
            return 'slots'
        s, e, bp = words(c, a1, 3)
        if not (s <= e and (e - s) % 16 == 0 and s % 8 == 0 and readable(c, s, e - s)):
            return 'slice'
        if not (bp % 8 == 0 and readable(c, bp, 16)):
            return 'beta'
        return None

    def snap(self, c):
        s, e, bp = words(c, c.regs[11], 3)
        w = words(c, s, (e - s) // 8)
        return [(w[2 * k], w[2 * k + 1]) for k in range((e - s) // 16)], tuple(words(c, bp, 2))

    def post(self, c, r):
        fs, beta = c.data
        if 'b1-shift-nobeta' in MUT:
            beta = (0, 0)
        cap, ptr, ln, es = evec(c, c.regs[10])
        if ln != len(fs) or cap < ln or es != [e_add(beta, f) for f in fs]:
            return 'shifted differs'
        return None

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 24

    def P(self, c):
        s, e = words(c, c.regs[11], 2)
        return 0 if e == s else align_size(e - s)

    D = P

    def bufs(self, c, r):
        a0 = c.regs[10]
        return buf(c.emu.peek(a0), c.emu.peek(a0 + 8), 16)

    def stop(self, c, x, mem):
        return stop_exact(c, x, self.P(c), False)


def jump(cols):
    cond, inv, flag = cols[5], cols[12], cols[13]
    return [e_add(flag, e_mul(*cond, *inv)), e_mul(*cond, *e_add(flag, ONE))]


class ConstraintsC(Contract):
    """`Table::constraints(&self, columns)`: `self` at `a1` (opcode at 72), the columns `a3` elements from `a2`; the
    `Vec<E>` at `a0`. `JUMP` (4) panics where the columns stop before index 13 (`Fail`)."""
    name = 'ConstraintsC'
    modules = ('Verifier.Layout.Table.Constraints',)
    shape = 'alloc'
    stops = True

    def pre(self, c):
        a0, a1, a2, n = c.regs[10:14]
        if not (on_caller_stack(c, a0, 24) and a0 % 8 == 0 and readable(c, a1, 80) and a1 % 8 == 0):
            return 'slots'
        if n and not (a2 % 8 == 0 and readable(c, a2, 16 * n)):
            return 'columns'
        return None

    def snap(self, c):
        a1, a2, n = c.regs[11:14]
        w = words(c, a2, 2 * n)
        return c.emu.peek(a1 + 72), [(w[2 * k], w[2 * k + 1]) for k in range(n)]

    def post(self, c, r):
        op, cols = c.data
        if op == 4 and len(cols) <= 13:
            return 'returned where the Model fails'
        want = jump(cols) if op == 4 else []
        cap, ptr, ln, es = evec(c, c.regs[10])
        if ln != len(want) or cap < ln or es != want:
            return 'constraints differ'
        return None

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 24

    def P(self, c):
        return align_size(32) if c.emu.peek(c.regs[11] + 72) == 4 else 0

    D = P

    def bufs(self, c, r):
        a0 = c.regs[10]
        return buf(c.emu.peek(a0), c.emu.peek(a0 + 8), 16)

    def stop(self, c, x, mem):
        op, cols = c.data
        return stop_exact(c, x, self.P(c), op == 4 and len(cols) <= 13)


def form_terms(c, a):
    """A `Form` at `a`: its terms `(monomial, coefficient)`, or None where a buffer is not in use."""
    if not vec_owned(c, a, 40):
        return None
    ptr, ln = c.emu.peek(a + 8), c.emu.peek(a + 16)
    ts = []
    for k in range(ln):
        t = ptr + 40 * k
        if not vec_owned(c, t, 8):
            return None
        mp, ml = c.emu.peek(t + 8), c.emu.peek(t + 16)
        ts.append((words(c, mp, ml), (c.emu.peek(t + 24), c.emu.peek(t + 32))))
    return ts


class FormEvalC(Contract):
    """`Form::evaluate(&self, column)`: `self` at `a0` (its buffers in use), the column `a2` elements from `a1`; the
    value's limbs in `a0`, `a1`. Panics where a monomial's index is past the column (`Fail`)."""
    name = 'FormEvalC'
    modules = ('Verifier.Layout.Form.Evaluate',)
    stops = True

    def pre(self, c):
        a0, a1, n = c.regs[10:13]
        if not (readable(c, a0, 24) and a0 % 8 == 0):
            return 'self'
        if n and not (a1 % 8 == 0 and readable(c, a1, 16 * n)):
            return 'column'
        if form_terms(c, a0) is None:
            return 'terms'
        return None

    def snap(self, c):
        a0, a1, n = c.regs[10:13]
        w = words(c, a1, 2 * n)
        return form_terms(c, a0), [(w[2 * k], w[2 * k + 1]) for k in range(n)]

    def post(self, c, r):
        ts, col = c.data
        if 'b1-form-first' in MUT:
            ts = ts[:1]
        acc = (0, 0)
        for mono, coef in ts:
            v = coef
            for i in mono:
                if i >= len(col):
                    return 'returned where the Model fails'
                v = e_mul(*v, *col[i])
            acc = e_add(acc, v)
        return None if (r[10], r[11]) == acc else 'value differs'

    def stop(self, c, x, mem):
        ts, col = c.data
        return stop_fail(c, x, any(i >= len(col) for mono, _ in ts for i in mono))


ALL = {'claim': [ClaimC()], 'claims_from': [ClaimsFromC()], 'try_map': [TryMapC()], 'shifted': [ShiftedC()],
       'constraints': [ConstraintsC()], 'form_eval': [FormEvalC()]}

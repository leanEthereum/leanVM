# Wave F1's contracts (`Rv64mcFaithful/ProofF/Shared/Contracts/Field.lean`, `Multilinear.lean`) for the capture
# fuzzer, with `f1model.py` (a port of the Model on limbs) as the reference. `ESliceH`: a slice `&[E]` at
# `(ptr, len)`, a nonempty one with `ptr` 8-aligned, in a window and outside the callee's stack. Mutation `f1-reduce`
# drops `reduce`'s `>>> 60` spill term from the reference.
from contracts.common import Contract, in_window, stop_fail, STACKLIM, MUT
import f1model as fm
from contracts import field as capture_field


def ref(f, *a):
    fm.MUT_REDUCE[0] = 'f1-reduce' in MUT
    return f(*a)


def eslice(c, ptr, n):
    """`ESliceH env sp ptr len xs m` without the list: None or the failure."""
    if n and ptr % 8:
        return 'pointer not 8-aligned'
    if n and not (in_window(ptr, 16 * n) and (ptr + 16 * n <= STACKLIM or c.sp <= ptr)):
        return 'slice not readable'
    return None


def elems(c, ptr, n):
    if n > 1 << 16:
        raise RuntimeError('slice of %d elements: above the fuzzer\'s 2^16 bound' % n)
    return [(c.emu.peek(ptr + 16 * k), c.emu.peek(ptr + 16 * k + 8)) for k in range(n)]


class Leaf(Contract):
    def post(self, c, r):
        want = self.want(c)
        if want is None:
            return None
        return None if (r[10], r[11]) == want else 'value differs'


class ClmulC(Leaf):
    name = 'ClmulC'
    modules = ('Verifier.Field.Clmul',)

    def want(self, c):
        p = ref(fm.clmul, c.regs[10], c.regs[11])
        return p & fm.M64, p >> 64


class EPowC(Leaf):
    name = 'EPowC'
    modules = ('Verifier.Field.E.Pow',)

    def want(self, c):
        return ref(fm.epow, (c.regs[10], c.regs[11]), c.regs[12])


class PolyEvalC(Leaf):
    name = 'PolyEvalC'
    modules = ('Verifier.Multilinear.PolyEval',)

    def pre(self, c):
        return eslice(c, c.regs[10], c.regs[11])

    def snap(self, c):
        return elems(c, c.regs[10], c.regs[11])

    def want(self, c):
        return None if c.data is None else ref(fm.poly_eval, c.data, (c.regs[12], c.regs[13]))

    def site(self, c):
        return 'len %s' % ('0' if c.regs[11] == 0 else '>0')


class IndexMleC(PolyEvalC):
    name = 'IndexMleC'
    modules = ('Verifier.Multilinear.IndexMle',)

    def want(self, c):
        return None if c.data is None else ref(fm.index_mle, c.data)


class DotC(Leaf):
    """`dot`, `eq_eval`: the value where the lengths agree; a stop (`a0 = 2`) only where they differ."""
    name = 'DotC'
    modules = ('Verifier.Multilinear.Dot',)
    stops = True
    fn = staticmethod(fm.dot)

    def pre(self, c):
        return eslice(c, c.regs[10], c.regs[11]) or eslice(c, c.regs[12], c.regs[13])

    def snap(self, c):
        return elems(c, c.regs[10], c.regs[11]), elems(c, c.regs[12], c.regs[13])

    def want(self, c):
        xs, ys = c.data
        if xs is None or ys is None:
            return None
        return ref(self.fn, xs, ys)

    def stop(self, c, x, mem):
        """`DotStop`/`EqEvalStop`: `a0 = 2 ∧` the Model fails, that is the lengths differ."""
        return stop_fail(c, x, c.regs[11] != c.regs[13])

    def post(self, c, r):
        if c.regs[11] != c.regs[13]:
            return 'returned with unequal lengths'
        return Leaf.post(self, c, r)

    def site(self, c):
        return 'lengths %s' % ('equal' if c.regs[11] == c.regs[13] else 'differ')


class EqEvalC(DotC):
    name = 'EqEvalC'
    modules = ('Verifier.Multilinear.EqEval',)
    fn = staticmethod(fm.eq_eval)


ALL = {'emul': [capture_field.EMulC()], 'clmul': [ClmulC()], 'epow': [EPowC()], 'poly_eval': [PolyEvalC()],
       'dot': [DotC()], 'eq_eval': [EqEvalC()], 'index_mle': [IndexMleC()]}

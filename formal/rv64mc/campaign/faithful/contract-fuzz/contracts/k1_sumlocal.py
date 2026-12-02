# `E::sum` over `verify_layer`'s closure 3 (`SumLocalC`, `ProofF/Keccak/SumLocal/Defs.lean`): the `Map` at `a0` of
# `weights.chunks(64).zip(&eq_lane)` and the closure's `&eq_z`; the sum `Model.atLocalRust weights eq_z eq_lane`, or
# the stop where it is `none`. `MUT`: `sumlocal-swap` swaps the reference's limbs.
from contracts.common import Contract, in_window, stop_fail, STACKLIM, MUT
from contracts.field import e_mul


def e_slice_ok(sp, ptr, n):
    """`ESliceH`'s address part (F1's, `b9be43ce5`): unless empty, 8-aligned, in a window and off the callee's
    stack; an empty slice asks nothing of its pointer."""
    return n == 0 or (ptr % 8 == 0 and in_window(ptr, 16 * n) and (ptr + 16 * n <= STACKLIM or sp <= ptr))


def obj_ok(sp, a, n):
    """An 8-aligned object of `n` bytes in a window and off the callee's stack."""
    return a % 8 == 0 and in_window(a, n) and (a + n <= STACKLIM or sp <= a)


def elems(e, ptr, n):
    return [(e.peek(ptr + 16 * k), e.peek(ptr + 16 * k + 8)) for k in range(n)]


def dot(xs, ys):
    if len(xs) != len(ys):
        return None
    s = (0, 0)
    for x, y in zip(xs, ys):
        p = e_mul(*x, *y)
        s = (s[0] ^ p[0], s[1] ^ p[1])
    return s


def at_local(ws, zs, ls):
    """`Model.atLocalRust`: `E::sum` of `e * dot(zs, chunk)` over `ws.chunks(64).zip(ls)`, `None` where a `dot`
    is."""
    s = (0, 0)
    for j in range(min((len(ws) + 63) // 64, len(ls))):
        d = dot(zs, ws[64 * j:64 * j + 64])
        if d is None:
            return None
        p = e_mul(*ls[j], *d)
        s = (s[0] ^ p[0], s[1] ^ p[1])
    return s


def read_map(e, sp, a):
    """`SumLocalPre`'s check, and the three lists: `None, why` or `(ws, zs, ls), None`."""
    if not obj_ok(sp, a, 64):
        return None, 'map'
    P, n, c, Q, end, idx, ln, V = (e.peek(a + 8 * k) for k in range(8))
    if c != 64 or idx != 0:
        return None, 'chunk size %d index %d' % (c, idx)
    if not e_slice_ok(sp, P, n):
        return None, 'weights slice'
    nl = (end - Q) // 16 if end >= Q and (end - Q) % 16 == 0 else -1
    if nl < 0 or not e_slice_ok(sp, Q, nl):
        return None, 'eq_lane slice'
    if ln != min((n + 63) // 64, nl):
        return None, 'zip length'
    if not obj_ok(sp, V, 24):
        return None, 'eq_z header'
    Z, nz = e.peek(V + 8), e.peek(V + 16)
    if not e_slice_ok(sp, Z, nz):
        return None, 'eq_z slice'
    if max(n, nl, nz) > 1 << 16:
        return None, 'too long'
    return (elems(e, P, n), elems(e, Z, nz), elems(e, Q, nl)), None


class SumLocalC(Contract):
    name = 'SumLocalC'
    modules = ('Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3',)
    stops = True

    def pre(self, c):
        return read_map(c.emu, c.sp, c.regs[10])[1]

    def snap(self, c):
        lists, _ = read_map(c.emu, c.sp, c.regs[10])
        return None if lists is None else at_local(*lists)

    def stop(self, c, x, mem):
        """`SumLocalStop`: `a0 = 2` exactly where `atLocalRust` is `None` (`snap`'s value)."""
        return stop_fail(c, x, c.data is None)

    def post(self, c, r):
        want = c.data
        if want is None:
            return 'returned where the Model fails'
        if 'sumlocal-swap' in MUT:
            want = want[::-1]
        return None if (r[10], r[11]) == want else 'sum differs'

    def site(self, c):
        lists, why = read_map(c.emu, c.sp, c.regs[10])
        if lists is None:
            return 'Pre fails: ' + why
        ws, zs, ls = lists
        return 'map %s; |ws| %d |zs| %d |ls| %d' % (c.region(c.regs[10], 64), len(ws), len(zs), len(ls))


CONTRACTS = {'k1sumlocal': [SumLocalC()]}

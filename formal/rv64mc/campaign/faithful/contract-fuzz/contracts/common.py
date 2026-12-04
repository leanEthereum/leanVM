# What every contract module shares: the image's environment (`AllocEnv.image`, `Total.lean`'s `stackLimit`), the
# Lean predicates `ReadOk`, `DstOk`, `InHeap` (`BytecodeNew/Cut.lean`, `BytecodeNew/Defs.lean`), and the base class a
# contract derives from. Standard library only.
BOT, TOP = 0x20000000, 0x78000000      # the heap, `AllocEnv.image`
ALLOC, ALLOC_SIZE = 0xa0002008, 48      # the allocator's static
STACKLIM, STACKTOP = 0xb0000000, 0xc0000000
STATIC = 0xa0000000
INPUT = 0x10000000
MUT = set()  # the deliberate mutations switched on (`capture.py --mutate`)


def _align(n):
    return 0 if n == 0 else max(n, 16) + (-max(n, 16)) % 8   # `llff.align_size`, none for no bytes


# `GrowOneSpecT`'s element sizes (`Rv64mcFaithful/ProofF/Alloc/Hyps.lean`), per template the image holds
GROW_SZ = {'Alloc.RawVec.RawVecU16.GrowOne': 2, 'Alloc.RawVec.RawVecK.GrowOne': 8, 'Alloc.RawVec.RawVecE.GrowOne': 16,
           'Alloc.RawVec.RawVecVecForm.GrowOne': 24, 'Alloc.RawVec.RawVecFoldRound.GrowOne': 32,
           'Alloc.RawVec.RawVecTVecUsizeEE.GrowOne': 40, 'Alloc.RawVec.RawVecColumnClaim.GrowOne': 48,
           'Alloc.RawVec.RawVecGluedClaim.GrowOne': 80}

# The bound-carrying twin's stand-ins (`Cap.charge_at_entry`): the drift, from the entry registers and memory, of a
# callee whose Lean contract has no Python twin. The allocator's is `alignSize` of the request (`x13`); `grow_one`'s
# is its new buffer, `alignSize (sz * max (2 cap) 4)` with `cap` the header's first word (`GrowOneSpecT`);
# `powers`' is `powersP count` (`PowersC`, `count` in `x13`); `deallocate`, `clmul`, `K::inv` and
# `multilinear_eval::<E>` (`ScopedTH`) have none.
CHARGES = {'LinkedListAllocator.Hole.HoleList.AllocateFirstFit': lambda regs, peek: _align(regs[13]),
           'Verifier.Field.Powers': lambda regs, peek: _align(16 * regs[13])}
CHARGES.update({m: lambda regs, peek: 0 for m in (
    'LinkedListAllocator.Hole.HoleList.Deallocate', 'Verifier.Field.Clmul', 'Verifier.Field.K.Inv',
    'Verifier.Multilinear.MultilinearEvalE')})
CHARGES.update({m: (lambda z: lambda regs, peek: _align(z * max(2 * peek(regs[10]), 4)))(z)
                for m, z in GROW_SZ.items()})


def bound_cut(cap, top):
    """The bound-carrying twin (round 6 of W2, N3), for every track whose cuts state a heap budget: a cut's check holds
    the real heap top to its stated bound, so a budget too small to cover what the path spent passes wherever the real
    run had slack. This mode follows the proof's bound instead: from a cut's stated `top` (`tau + delta`), each call
    that returns to the cut's frame adds its charge (`Cap.bound_charge`), and at the frame's next cut the sum must be
    at most that cut's stated `top`; it then restarts from there. The proofs credit no reuse of freed memory, so the
    charges are what they spend: a callee's contract `D` where it has one (any contract `CONTRACTS` holds), a
    stand-in from `CHARGES` (the allocator, `grow_one`), else its observed drift. Switched on by `cap.bound_on()`; a
    track calls it from its `Hp` check and gets an error message or `None`."""
    b = cap.bound
    if b is None or not cap.stack:
        return None
    k = id(cap.stack[-1])
    s = b.get(k)
    b[k] = [top, cap.curcut, 0, 0]
    if s is not None and getattr(cap, 'bound_n', None) is not None and s[0] + s[2] <= top:
        cap.bound_n[(s[1], cap.curcut)] += 1
    if s is not None and s[0] + s[2] > top:
        return 'bound: %s\'s stated bound plus %d charged over %d calls is %d above %s\'s stated bound' % (
            s[1], s[2], s[3], s[0] + s[2] - top, cap.curcut)
    return None


def in_window(a, w):
    """`inWindow` (`EndStatement.lean`)."""
    return (0x10000000 <= a and a + w <= 0x78000000) or (0xa0000000 <= a and a + w <= 0xc0000000)


def read_ok(sp, a, n):
    """`ReadOk env sp a n`: the doublewords of `[a, a + n)` in a window and outside the callee's stack."""
    if n == 0:
        return True
    lo, hi = a // 8 * 8, (a + n + 7) // 8 * 8
    return in_window(lo, hi - lo) and (hi <= STACKLIM or sp <= lo)


def dst_ok(sp, a, n):
    """`DstOk env sp a n`: the doublewords of `[a, a + n)` in the heap or the caller's stack."""
    if n == 0:
        return True
    lo, hi = a // 8 * 8, (a + n + 7) // 8 * 8
    return (sp <= lo and hi <= STACKTOP) or (BOT <= lo and hi <= TOP)


def off_free(live, a, n):
    """`OffFree env live a n`: empty, outside the heap, or inside a block in use (`live`: address to size)."""
    outside = (a + n <= BOT or TOP <= a) and (a + n <= ALLOC or ALLOC + ALLOC_SIZE <= a)
    return n == 0 or outside or any(b <= a and a + n <= b + s for b, s in live.items())


def in_heap(a, n):
    """`InHeap env a n`: inside the heap, 8-aligned."""
    return BOT <= a and a + n <= TOP and a % 8 == 0


def apart(a, n, b, m):
    return a + n <= b or b + m <= a


MIN_SIZE = 16  # `Llff.minSize`


def room(tau, P):
    """`Room env.alloc tau P` (`Heap/Frame.lean`): `tau + P + minSize <= top`."""
    return tau + P + MIN_SIZE <= TOP


def halted(x, v):
    """The halting `ECALL` (`t0 = 0`) with `a0 = v`."""
    return x[5] == 0 and x[10] == v


def stop_abort(c, x):
    """The plain stop `a0 = 2`."""
    return None if halted(x, 2) else 'stops with t0 %d a0 %d, not a0 = 2' % (x[5], x[10])


def stop_exact(c, x, P, fail):
    """The exact stop `a0 = 2 ∧ (¬ Room tau P ∨ Fail)` (batch I's shape); `fail` is the Model's failure on the
    call's arguments."""
    r = stop_abort(c, x)
    if r is not None:
        return r
    return None if not room(c.tau, P) or fail else 'stops with Room at P %d and no Model failure' % P


def stop_fail(c, x, fail):
    """The exact stop `a0 = 2 ∧ Fail`, for a function that cannot run out of heap."""
    r = stop_abort(c, x)
    return r if r is not None else None if fail else 'stops where the Model does not fail'


class Contract:
    """A contract over `HoldsTH`/`ContractTH`, checked at every dynamic call of `modules` (`GenF` module names).

    A method receives the call `c` (`c.regs` the entry registers, `c.sp`, `c.emu` the machine, `c.data` what
    `snap` stored, `c.tau`, `c.region(p, n)`), and `post` also the return registers `r`. `pre` and `post` return
    None or a failure message; `out(c, a)` is the frame's `Out` at the doubleword `a`; `P`, `D` the peak and drift
    (`alignSize`-charged); `own(c)` the blocks it may free; `bufs(c, r)` the blocks it returns (shape `alloc`)."""
    name = '?'
    modules = ()
    shape = 'none'          # none, scoped, alloc, consume
    stops = False           # may the call reach `halt`? (False: `HoldsTH`'s default `Stop := False`)
    expected_vacuous = False  # Pre failures expected (a narrower existing contract): reported, not failures

    def pre(self, c):
        return None

    def snap(self, c):
        return None

    def stop(self, c, x, mem):
        """For `stops = True`: the call halted with registers `x` and memory `mem`; None or a failure."""
        return stop_abort(c, x)

    def post(self, c, r):
        return None

    def out(self, c, a):
        return False

    def P(self, c):
        return 0

    def D(self, c):
        return 0

    def own(self, c):
        return []

    def bufs(self, c, r):
        return []

    def site(self, c):
        """Extra per-call-site facts to tabulate (a hashable value), or None."""
        return None

    # The Model route (`model_route.py`): `model_args(c, r)` the call's arguments as Nats and `model_want(c, r)` the
    # line the Lean `f` must print for them; `model_src` defines `f : List Nat → String` over `model_imports`.
    model_imports = ()
    model_src = None

    def model_args(self, c, r):
        return None

    def model_want(self, c, r):
        return None

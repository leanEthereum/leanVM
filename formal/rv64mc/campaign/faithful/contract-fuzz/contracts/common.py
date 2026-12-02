# What every contract module shares: the image's environment (`AllocEnv.image`, `Total.lean`'s `stackLimit`), the
# Lean predicates `ReadOk`, `DstOk`, `InHeap` (`BytecodeNew/Cut.lean`, `BytecodeNew/Defs.lean`), and the base class a
# contract derives from. Standard library only.
BOT, TOP = 0x20000000, 0x78000000      # the heap, `AllocEnv.image`
ALLOC, ALLOC_SIZE = 0xa0002008, 48      # the allocator's static
STACKLIM, STACKTOP = 0xb0000000, 0xc0000000
STATIC = 0xa0000000
INPUT = 0x10000000
MUT = set()  # the deliberate mutations switched on (`capture.py --mutate`)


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


def in_heap(a, n):
    """`InHeap env a n`: inside the heap, 8-aligned."""
    return BOT <= a and a + n <= TOP and a % 8 == 0


def apart(a, n, b, m):
    return a + n <= b or b + m <= a


class Contract:
    """A contract over `HoldsTH`/`ContractTH`, checked at every dynamic call of `modules` (`GenF` module names).

    A method receives the call `c` (`c.regs` the entry registers, `c.sp`, `c.emu` the machine, `c.data` what
    `snap` stored, `c.tau`, `c.live_at_entry()`), and `post` also the return registers `r`. `pre` and `post` return
    None or a failure message; `out(c, a)` is the frame's `Out` at the doubleword `a`; `P`, `D` the peak and drift
    (`alignSize`-charged); `own(c)` the blocks it may free; `bufs(c, r)` the blocks it returns (shape `alloc`)."""
    name = '?'
    modules = ()
    shape = 'none'          # none, scoped, alloc, consume
    stops = False           # may the call reach `halt`?

    def pre(self, c):
        return None

    def snap(self, c):
        return None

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

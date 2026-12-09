# Import this in zkDSL .py files (`from snark_lib import *`) so editors and
# linters resolve the builtins. The compiler skips the import; it does not
# include other source files (single-file programs only). Resolved through
# `extraPaths` in the root pyrightconfig.json; see zkDSL.md. A guest is not a
# runnable Python file: its `*_PLACEHOLDER` names are filled in at compile time,
# so `import`ing one raises NameError.

from typing import Any, Optional

Const = Any
"""Parameter annotation: `def f(k: Const, x):`, where `k` is a compile-time
argument; the compiler specializes the function per distinct constant."""


class _Elt:
    """A 128-bit machine word in E = GF(2^128), represented as a quadratic tower
    over K = GF(2^64). Indices and addresses are K-valued powers of GEN, i.e.
    "in the exponent": `GEN ** k` is the k-th index and `x * GEN` its successor.
    A heap pointer is K-valued too; `buf[i]` is the write-once cell at `buf * i`."""

    def __add__(self, other):  # field addition = XOR
        _ = other
        return _Elt()

    __radd__ = __add__

    def __mul__(self, other):  # tower-field product
        _ = other
        return _Elt()

    __rmul__ = __mul__

    def __truediv__(self, other):  # field division a / b = a · b⁻¹ (single slash)
        _ = other
        return _Elt()

    __rtruediv__ = __truediv__

    def __pow__(self, k: int):
        _ = k
        return _Elt()

    def __getitem__(self, idx):  # heap read m[self · idx]
        _ = idx
        return _Elt()

    def __setitem__(self, idx, value):  # heap store m[self · idx] (write-once)
        _ = idx, value


GEN = _Elt()
"""The fixed generator g = x of K^× = GF(2^64)^× (order 2^64 - 1)."""


def hint_decompose_bits(bits, value, nbits: int) -> None:
    """Computed advice: the prover writes the `nbits` bits of `value` into the
    `bits` buffer. UNCONSTRAINED: the caller must check booleanity and that the
    bits reconstruct `value` (a range check that `value < 2^nbits`)."""
    _ = bits, value, nbits


def hint_decompose_bits_exponent(bits, x, nbits: int) -> None:
    """Computed advice: the prover writes the `nbits` bits of n, where x = g^n
    (recovered by a bounded discrete log at witness generation), into `bits`.
    UNCONSTRAINED: the caller checks booleanity and Π g^(bit_j 2^j) == x."""
    _ = bits, x, nbits


def hint_decompose_digits_exponent(dest, x, nbits: int, ndigits: int, digit_bits: int, start) -> None:
    """Computed advice: the prover writes g^d_j for the `ndigits` base-2^digit_bits
    digits d_j of n >> start, where x = g^n, n < 2^nbits; `start` is a compile-time
    integer or a runtime g-power g^start. UNCONSTRAINED: the caller range-checks each
    digit and pins their weighted product to x."""
    _ = dest, x, nbits, ndigits, digit_bits, start


def hint_windows_exponent(dest, value, start: int, width: int, count: int, at: int = 0) -> None:
    """Computed advice: the prover writes `count` windows of `width` bits of `value`,
    from bit `start` on, into `dest` from cell `at`, each as g^n for n the integer
    its bits spell. UNCONSTRAINED: the caller range-checks each window and ties the
    windows back to `value`."""
    _ = dest, value, start, width, count, at


def hint_log2_ceil(bits, nbits: int, floor: int) -> _Elt:
    """Computed advice: returns `g^max(log2_ceil(v), floor)`, where `v` is the
    integer the `nbits`-cell `bits` buffer decodes to. The prover fills it at
    witness-generation; it is UNCONSTRAINED, so the caller must verify it (see the
    log2_ceil_in_the_exponent wrapper in the recursion guest). log2 = base-2 log of the integer, NOT the
    discrete log base g that `log(...)` means."""
    _ = bits, nbits, floor
    return _Elt()


def const(e):
    """`if const(a == b):` asks for the branch to be decided while compiling, and
    `const(e)` in a value position asks for `e` itself to be read that way.

    Two things follow. The condition must be decidable then (both sides
    compile-time integers), and it is read with INTEGER arithmetic, which is the
    regime a compile-time constant lives in. Without the wrapper, a condition
    whose integer and field readings disagree is rejected rather than silently
    decided one way, since `+` is XOR in a value. A folded branch is
    straight-line code, so unlike a runtime branch its bindings outlive it."""
    return e


def log(x) -> int:
    """The discrete log base GEN: `x = GEN ** log(x)`. Only meaningful inside
    a range-check assert (`assert log(x) < log(GEN ** k)`, equivalently
    `assert log(x) < k`, proves `x ∈ {GEN**0, …, GEN**(k-1)}` in 3 cycles),
    or as the scrutinee of `match`."""
    _ = x
    return 0

# @inline decorator (does nothing in Python execution)
def inline(fn):
    return fn


def match(value: int, *args):
    """A `match` with generated arms: `match(log(x), range(a, b),
    lambda i: …, …)` expands to one arm per integer of the contiguous ranges
    (which must start at 0), the lambda applied to the concrete value; the
    results bind to the assignment targets. In Python execution, finds the
    matching range and calls its lambda."""
    for i in range(0, len(args), 2):
        rng, fn = args[i], args[i + 1]
        if value in rng:
            return fn(value)
    raise AssertionError(f"value {value} not in any range")


def mul_range(start, stop) -> list:
    """The loop counter walked in the exponent: from element `start` to `stop`
    (exclusive), ×GEN each iteration. `start` is a compile-time power of GEN
    (`1`, `GEN`, or `GEN ** k`); `stop` is one too, or else a runtime g-power
    element the walk must be able to reach."""
    _ = start, stop
    return []


def unroll(a: int, b: int) -> range:
    """Compile-time unrolling: the body is replicated for i = a, …, b-1, the
    counter substituted as an integer literal (usable as a stack index, slice
    bound, or `Const` argument). Bounds are compile-time integers, including
    `Const` parameters."""
    return range(a, b)


def HeapBuf(n) -> _Elt:
    """Allocate a fresh, disjoint heap buffer; evaluates to its pointer (a
    fresh g-power). `n` is either an integer literal (compile-time size), or a
    runtime value carrying the cell count *in the exponent*: `g^k` allocates
    `k` cells, so a size derived from a g-power count is plain field arithmetic
    (`HeapBuf(cnt * cnt)` is `2·log(cnt)` cells). Allocation is a prover
    convenience, so an under-size only trips write-once."""
    _ = n
    return _Elt()


def StackBuf(n: int) -> _Elt:
    """Allocate `n` consecutive frame (stack) cells. A size-2 StackBuf holds a
    256-bit value and is a valid `keccak` operand; a size-3 one holds a digest
    and a sponge state's token."""
    _ = n
    return _Elt()


def addr(buf) -> _Elt:
    """The g-address of a StackBuf's first cell, so a frame run can be pointed
    at: `p = addr(sb)` binds a pointer whose `p[i]` / `p * GEN ** k` behave like
    a HeapBuf's, while `sb[k]` itself stays a direct frame cell. Costs one
    materialization of `fp` per function (2 DEREFs, amortized; free in `main`).
    Only valid as the whole right-hand side of an assignment."""
    _ = buf
    return _Elt()


def hint_witness(dest, name: Optional[str] = None) -> Any:
    """Take the next ENTRY (a slice of values) of the named prover witness
    stream.

    Two forms. As a statement, `hint_witness(dest, "name")` fills `dest` (a
    StackBuf, or a StackBuf/HeapBuf slice of any length). As an expression,
    `x = hint_witness("name")` binds ONE value and needs no destination, the
    entry then having to hold exactly one value.

    The same symbol may be hinted many times, each call popping the next entry
    (the prover's `witness` argument; test programs declare one `# witness name: v1, …`
    line per entry). Zero cycles either way, and the values are completely
    UNCONSTRAINED: the program must constrain them itself (asserts, range
    checks, hashes)."""
    _ = dest, name
    return _Elt()


def assert_in_k(a, b) -> None:
    """Prove that both machine words are GF(2^64)-valued. This is the sole
    packing-related intrinsic and lowers to one untaken JUMP."""
    _ = a, b


def assert_gpow(x) -> None:
    """Prove that `x = GEN ** e` with `e` below the memory size, by one DEREF
    through it: the lower half of `assert log x < k`, without an upper bound."""
    _ = x


def hint_f128_limbs(dest, value) -> None:
    """Computed advice: write the first `len(dest)` GF(2^64) coordinate limbs
    of `value` into a 1-to-2-cell StackBuf. UNCONSTRAINED; callers bind the
    result with `assert_in_k` and field reconstruction."""
    _ = dest, value


def keccak(
    a,
    b,
    out,
    *,
    tail=None,
    len: Optional[int] = None,
    state=None,
    trunc: Optional[int] = None,
    imm: Optional[int] = None,
) -> None:
    """The leanVM hash (Keccak-256) of at most 128 bytes, one `KECCAK`
    instruction. The message cells are `a` (2 cells), `b` (2 cells) and `tail`
    (4 cells, none when omitted), and the message is their first `len` bytes
    (all of them by default). A cell wholly past `len` must be a literal 0 (a
    compile error otherwise); the bytes past `len` in the cell where the message
    ends must be zero, which the circuit does not enforce. `out` receives the
    digest when it is a 2-cell run, or its first cell when it is a 1-cell run
    (write-once: if `out` was already written, this asserts it equals the
    result). `trunc=1` writes the digest's first 18 bytes as a slot: the second
    cell keeps bytes 16 and 17 and is zero above them. `imm=`, a compile-time
    64-bit word, is added to the high limb of message cell 2.

    `state=` makes it the Fiat-Shamir duplex step, with no padding: the eight
    message cells are added to lanes 0..16 of the state whose token `state`
    holds (a 3-cell run a keccak wrote, or its token cell), its other lanes
    kept. `out` is then a 3-cell run: the digest, then the new state's token.

    Message and output operands are StackBufs or slices `buf[lo:hi]` of the right
    size, or lists of words (a literal `0` is known to be zero); heap runs are
    bridged through the stack, one DEREF per cell."""
    _ = a, b, out, tail, len, state, trunc, imm


def keccak_cells(
    cells,
    out,
    *,
    state=None,
    len: Optional[int] = None,
    final: Optional[int] = None,
    trunc: Optional[int] = None,
    imm: Optional[int] = None,
) -> None:
    """The leanVM hash of the message `cells` holds (a StackBuf, a slice with
    compile-time bounds, a list of words, or a comprehension over `unroll`), its
    first `len` bytes (all of them by default, and past `len` as for `keccak`),
    136 bytes a `KECCAK` instruction, each block continuing the one before it
    through a token. `out`, `trunc` and `imm` are as for `keccak`.

    `state` continues the hash whose token it holds (a 3-cell run a keccak wrote,
    or its token cell), whose message so far is a whole number of 17-cell block
    pairs. `final=0` absorbs the cells zero-extended to whole blocks, with no
    padding, and writes the state's token into the last cell of a 3-cell `out`.
    A token is continued once."""
    _ = cells, out, state, len, final, trunc, imm


def free_skip(*, free: str) -> None:
    """Pop the hint stream `free`'s next entry for no `KECCAK`: it keeps a loop's
    pops per iteration constant."""


def keccak_row(cells, out, *, tok=None, imm: Optional[int] = None, free: Optional[str] = None, **flags) -> None:
    """One `KECCAK` with every operand named and no padding added: `cells` the
    nine message cells (a list; a literal 0 the shared zero cell, the 7th and
    8th read as a run), `out` the stack run the flags write (`out`, `out + 1`,
    the token at `out + 2`), `tok` a linked row's token, `free` the hint stream
    of the hinted value. `flags` are `isa::KeccakFlags`'s: `odd`, `w0`, `w1`,
    `trunc`, `more`, `cont`, `kp`, `start`, `chain`, `node_l`, `node_r`, `dig`,
    `enc` (0 or 1), `shift` and `sw` (0 to 7)."""
    _ = cells, out, tok, imm, free, flags

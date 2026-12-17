# zkDSL Language Reference (leanVM)

The zkDSL is a Python-syntax language that compiles to the leanVM ISA: six instructions (`XOR`, `MUL`, `SET`, `DEREF`, `JUMP`, `KECCAK`) over the binary field GF(2^192), with write-once memory and all indices carried "in the exponent" as powers of a fixed generator. For the underlying VM and proving system, see [`doc/leanvm/main.tex`](../../doc/leanvm/main.tex).

Source files use the `.py` extension and are **Python-shaped**: they import the [`snark_lib`](snark_lib.py) stub, which defines `GEN`, `log`, `mul_range`, `HeapBuf`, `StackBuf`, `assert_in_k`, `keccak`, `keccak_cells` and `keccak_row`, so editors and linters resolve the intrinsic names. The compiler skips the import. Ordinary helpers such as `pack64x2` are defined in the single-file guest. A program that uses placeholders is not a runnable Python file: its `*_PLACEHOLDER` identifiers are undefined until the host fills them in, so importing it raises `NameError`.

Entry points: `zkdsl_compiler::parse` / `parse_with_replacements` → `zkdsl_compiler::compile`, a `CompiledProgram` (crate `isa`) → `isa::Program::from` → `cpu::prove` / `verify` in `crates/prover/lean_vm_core`.

## Dev experience

The repo ships a root [`pyrightconfig.json`](../../pyrightconfig.json) with `"extraPaths": ["crates/zkdsl_compiler"]`, so any `.py` program anywhere in the repo resolves `snark_lib` when the repo root is opened in the editor. A placeholder-free program also runs as plain Python (`PYTHONPATH=crates/zkdsl_compiler python3 crates/zkdsl_compiler/tests/programs/foo.py`); the stubs are no-ops, so this only checks that the file is well-formed.

## The field, and indices in the exponent

The fields are

`K = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)` and `E = K[y]/(y^3 + y + 1) = GF(2^192)`, a word `c0 + c1*y + c2*y^2` with `c0, c1, c2 ∈ K`.

Machine **words** (the contents of a memory cell, an immediate, a hashed value) are elements of `E`. **Addresses**, the program counter, the frame pointer, the `JUMP` condition, read counters, operands, opcodes, and domain separators live in the 64-bit subfield `K = GF(2^64)`. There are no runtime integers.

- `+` is field addition = bitwise **XOR** (192-bit on words, so `x + x == 0`),
- `*` is multiplication in `E`; for g-powers and addresses it stays within `K`,
- `/` is runtime field division, `a / b = a · b⁻¹`. It costs one `MUL`: the compiler leaves the quotient cell unset and emits the checked relation `quotient · b == a`, which witness generation back-solves. A zero divisor under a nonzero dividend is unprovable; `0 / 0` leaves the quotient unconstrained (any value satisfies the relation), so never divide where both operands can be zero. This is distinct from `//`, compile-time integer floor division in sizes and indices,
- an integer literal `n < 2^192` is the full machine word whose three 64-bit limbs its bits spell: `c0` its bits 0 to 63, `c1` its bits 64 to 127, `c2` its bits 128 to 191. So every word has a literal. Thus `5` is `1 + x^2`, not the integer five, the literal `18446744073709551616` (`2^64`) is the tower element `y`, and `340282366920938463463374607431768211456` (`2^128`) is `y^2`. Integer arithmetic stays below `2^128`, so a literal of `2^128` or more is a value only, with no integer reading: an index, a bound or a `const(...)` rejects it, and a global constant over one is a field expression. Written `2 ** 64` in a value position it is not: `**` there is a field power, so it is `x^64` reduced. `const(2 ** 64)` is the literal,
- `GEN` is the fixed generator `g = x` of the 64-bit subfield `K^×` (multiplicative order `2^64 − 1`),
- `GEN ** e` is the compile-time constant `g^e ∈ K` (`**` takes base `GEN` and a compile-time integer exponent: a literal, a constant, an `unroll` variable, `len(...)`, or index arithmetic of those). So `buf[GEN ** i]` names heap cell `i` directly inside an `unroll` loop, with no running-pointer cursor.
- constant arithmetic means different things in the two positions, and this is a silent trap: `a + b` on two constants is **integer** addition in an index, a bound or a keyword (`buf[GEN ** (i + 1)]`, `unroll(0, n + 1)`, `len=16 * (q + 1)`), and **XOR** in a value, where `1 + 1` is `0`. So a literal built in a value position must not add overlapping integers: `tweak = base + (level + 1) * SHIFT` drops the whole term on odd levels. Products are safe (an integer times a power of two below `2^64` is that shift, as long as no bit leaves its limb; times `y` it is a shift only of a word with `c2 = 0`, since `y^3 = y + 1`); to add, name the regime with `const(...)`: `tweak = base + const((level + 1) * SHIFT)`.
- a **global constant** and a **`Const` parameter** are integer-arithmetic throughout, which is deliberate (it is what makes a derived size right) but means the same text means different things in the two places: `STEP = 3 + 1` is the integer `4` everywhere it appears, while the identical `x = 3 + 1` written inside a function is the field element `2`. Neither is wrong; they are two regimes, and a name crossing between them is where the trap bites.
- a **compile-time `if`** must say which regime it means when the two disagree. The fold decides on the integer reading while the runtime test of the same condition compares field values, so `if 3 + 1 == 4` is true one way and false the other. Such a condition is **rejected**; write `if const(3 + 1 == 4):` to decide it with integer arithmetic, or spell the operands so the two readings agree (a product or a shift rather than a sum of overlapping integers). A condition whose readings already agree needs no wrapper.
- `base ** e` with a **non-`GEN`** base and a compile-time exponent `e` below `2^32` is square-and-multiply: integer arithmetic in an index/bound position (`2 ** c`), or field arithmetic in a value position (`x ** k`, e.g. a loop counter `g^i` raised to a stride to reach cell `i·stride`). The base may be runtime.

A logical **index** `i` is carried as `g^i` in the 64-bit subfield (order `2^64 − 1`): incrementing is one multiplication by `GEN`, and memory/bytecode addresses are g-powers. This is the design idiom of the whole VM: loops, heap addressing, and range checks below all live in the exponent, in `K`.

## Program shape

A program is a **single** `.py` file:

```python
from snark_lib import *   # for Python tooling; skipped by the compiler


def main():               # required entry point, with no parameters
    ...
    return                # bare: main has no caller, so a value here is a compile error

def helper(a, b):         # other functions
    ...
    return a * b
```

`import snark_lib` / `from snark_lib import *` are the only imports accepted, each unindented and alone on its line (a comment may follow); anything else is a compile error, including a named import, an alias, a function-local import or a `;` statement after the import (no multi-file programs yet). Comments (`#`) and blank lines are free. Indentation is block structure, as in Python. A line ends at `\n` or `\r\n`, is indented with spaces, holds no control character but a tab, and is ASCII outside comments and string literals: a lone `\r`, where Python starts a new line, a form feed, after which Python restarts the indentation count, a tab in the indentation, which an editor shows four or eight columns wide, and a non-ASCII name, which Python reads NFKC-normalized (`𝐱` is `x`), are compile errors. A string literal (a `print` label, a `hint_witness` stream name) runs from one `"` to the next, so outside comments a backslash, a `'`, two literals in a row (`"a""b"`, `"""`) and a prefixed literal (`f"…"`) are compile errors: Python reads each as other string syntax, which ends the string, and with it the line, somewhere else.

Ordinary functions may return scalars, `HeapBuf` pointers, and `StackBuf` values, including mixtures in a tuple return. A returned `StackBuf(n)` has a compile-time-known size: its `n` cells are copied through `n` consecutive return slots and the caller binds the result as a new `StackBuf(n)`. A `HeapBuf` return is just its one-cell pointer; the allocation hint already ran where the buffer was created, so no size metadata needs to cross the call.

## Public input

Memory cells `m[0]` and `m[1]` hold the two public-input words, each a machine word. A program *publishes* results by asserting them against those cells through the write-once heap store (the pointer `g^0` addresses absolute memory):

```python
p = GEN ** 0
p[1] = result_a     # m[p·1]  = m[0], an equality assert against the public input
p[GEN] = result_b   # m[p·g] = m[1]
```

Test programs under `tests/programs/` declare the public input they expect with a top-of-file annotation of two constant elements (or omit it to run with two zeros); the generic harness `tests/suite/py_source.rs` proves and verifies every program in the directory:

```python
# public_input: GEN ** 89, 101229015297003380629709256178361811305
```

## Global constants and placeholders

Above the functions (after the optional `snark_lib` import) a program may declare **global constants**, top-level `NAME = <const-expr>`:

```python
from snark_lib import *

N = 8                    # an integer size / value
STEP = GEN ** 2          # a g-power constant (index carried in the exponent)
WIDE = N + 1             # compile-time INTEGER arithmetic (`+ - * / **`);
                         # references to *earlier* constants are allowed

def main():
    buf = StackBuf(N)    # a constant is a plain literal: usable as a size,
    x = GEN ** N         # a `**` exponent, a stack/slice index, an operand,
    assert log(x) < WIDE # an `assert log _ < _` bound, or a `Const` argument
    return
```

Each constant is **evaluated as a compile-time integer expression** (or a field-valued one such as `GEN ** 2`) and substituted as a single literal everywhere its name appears below, so unlike a `Const` parameter it needs no call site and works in every literal position. Integer arithmetic is the point: it is what makes a derived size come out right, as in `N_TWEAK_WORDS = 2 + CHAIN_STEPS * V + LOG_LIFETIME`. Constants must precede the `def`s and are resolved *before* variables, so a constant name is **reserved**: do not reuse it as a function, parameter or local name. A constant may not take the name of a builtin or of the language's own words (`GEN`, `log`, `range`, `unroll`, `mul_range`, `print`), which it would replace everywhere they appear. A constant whose integer arithmetic overflows a `u128`, goes negative or divides by zero is an error, not a field value. A constant that is a literal of `2^128` or more, or a field expression over one, is substituted as its literal. Text inside a string literal (a stream name, a print label) is never substituted. (Syntactically, `N = 8` is just a Python module global.)

**Placeholders** let a host fill values at compile time without editing the source. Any identifier may be mapped to replacement text before parsing (`parse_with_replacements`, taking a `BTreeMap<String, String>`); the replacement is identifier-bounded (`FOO` does not touch `FOOBAR`). The idiom is a placeholder feeding a constant:

```python
V = V_PLACEHOLDER        # with replacement  "V_PLACEHOLDER" ↦ "128"
LOG_LIFETIME = LOG_LIFETIME_PLACEHOLDER

def main():
    ...                  # V is the constant 128 throughout
```

so one source template compiles at many sizes. An unfilled placeholder (no replacement, no matching constant) is a compile error, not a silent variable.

### Constant arrays

A global constant may be a **list literal**, `NAME = [a, b, c]`, of compile-time values (integers or field values, each a `<const-expr>`). As in Python, it may end with one trailing comma, but an empty element (`[a, , c]`) is a compile error. Unlike a scalar constant it is **not** textually substituted; it is carried to lowering and consumed at compile time:

```python
QUERIES = [290, 177, 145]          # or QUERIES = QUERIES_PLACEHOLDER, filled "[290, 177, 145]"
Z       = [Z0_PLACEHOLDER, Z1_PLACEHOLDER, Z2_PLACEHOLDER]   # arbitrary field values

def main():
    for lvl in unroll(0, len(QUERIES)):     # len(NAME) is a compile-time count
        n = QUERIES[lvl]                     # NAME[i] with a compile-time index i
        row = buf[GEN ** QUERIES[lvl]]       #   (i a literal / constant / unroll var)
        ...
```

`NAME[i]` yields the element (as a field value in value position, or as an integer where an index / slice bound / `unroll` count / `**` exponent is expected), and `len(NAME)` its length. The index `i` must be compile-time (a literal, a constant, or an `unroll` variable). This is what lets one source file adapt to a per-level config vector (query counts, fold factors, sizes) without Rust-side code generation. Nested lists are not (yet) supported: flatten a 2-D table into one array plus an offsets array.

## Functions

```python
def f(a, b):
    return a + b, a * b   # multiple returns

def main():
    x, y = f(3, 5)        # tuple assignment
    f(3, 5)               # statement: returns discarded
    return
```

An assignment must bind as many names as the function returns. To use only `x`, still bind `y`; to discard every result, call the function as a statement.

Functions may recurse. Each call gets a **fresh frame**: the frame pointer is prover-hinted (write-once memory makes an unconstrained cell prover-chosen), arguments and the return address/frame are stored with `DEREF`s, and control transfers with one `JUMP`. Cost: about `n_args + n_returns + 4` instructions per call. A function's result count is that of its top-level `return`, so one that returns values must end in an explicit `return`; one that returns nothing may leave it out, the compiler closing it with a bare `return`. In `main`, a `return` may only be the last statement and takes no value; there it is a no-op (main halts at a sentinel automatically); one in a `mul_range` body leaves the loop.

### `StackBuf` parameters

```python
def merkle_node(left: StackBuf(2), right: StackBuf(2)):
    out = StackBuf(2)
    keccak(left, right, out)
    return out
```

`s: StackBuf(n)` marks a parameter as a **run of n cells**, passed whole. The caller must pass a `StackBuf` of exactly that size (a whole named one: a slice is not yet accepted), and the run is copied into the callee's frame.

Those cells arrive **already written**, unlike a local `StackBuf`'s, so a store into one is the write-once equality *assertion* rather than a fresh store. That is what makes a callee able to pin its caller's values: `s[k] = <checked value>` inside the callee asserts that the caller's cell already held it. It also means a run parameter initializes nothing, so passing a partly-written buffer passes its unwritten cells, which the prover then chooses, exactly as anywhere else.

A fused `match` arm cannot pass one: the fused dispatch writes one cell per argument, so give such arms `Const` arguments and let each specialize instead, or make the callee `@inline`. This is otherwise the same mechanism a `StackBuf` **return** already used, in the other direction: the argument area is a width rather than a count, and a run occupies the cells its size asks for. Without it a two-cell value could come out of a function whole but only go in through a `HeapBuf` pointer or an `@inline` expansion, which grows the caller's frame at every call site.

### `Const` parameters

```python
def hash_pair(buf, k: Const):
    h = StackBuf(2)
    keccak(buf[k * 2:k * 2 + 2], buf[k * 2:k * 2 + 2], h)
    return h[0], h[1]
```

`k: Const` marks a **compile-time parameter**: the call site must pass a constant (an integer literal, `GEN ** k`, or a literal-bound name), and the compiler *specializes* the function per distinct constant tuple, a monomorphized copy (`hash_pair__L1`) with the parameter substituted as its literal, shared by every call with the same constants; only the runtime arguments are passed. Inside the body the parameter *is* the literal, so it works in compile-time positions: stack indexes, slice bounds. Rebinding it at the body's own level shadows the literal from there on; a rebinding inside an `if` or an `unroll` is rejected, since such a binding may outlive its block and the substitution, made first, cannot tell. A function with a `Const` parameter is a template: it is never lowered itself. The idiomatic pairing dispatches a runtime index to a const-indexed helper:

```python
r = match(log(x), range(0, 4), lambda i: hash_pair(buf, i))
```

### `@inline`: inline a function at its call sites

```python
@inline
def combine(a, b, k: Const):
    s = StackBuf(2)
    if k % 2 == 0:      # a folded `if` (see below): baked per Const value
        s[0] = a
    else:
        s[0] = b
    s[1] = a + b
    return s[k % 2]
```

An `@inline` function is **expanded at each call site** instead of emitting a real call: no frame, no argument/return `DEREF`s, no call/return `JUMP`s. Its body must end with one top-level `return`. Builtins, ordinary calls, nested inline calls, tuple assignments, `match`, `if`, and `unroll` are allowed; `mul_range` loops and nested/early returns are rejected. Ordinary calls retain their own frames; nested inline calls expand recursively, with direct or indirect recursive expansion rejected.

An `@inline` function may also **return a `StackBuf`**: the caller's binding aliases the returned cell run (zero copies), and `StackBuf` arguments alias likewise. A returned value binds as `name = <that expression>` would, so only a computed value takes a cell of its own (and `addr(sb)`, which a return materializes), and a returned `StackBuf` element is read where the name is used, as with a `let`; a compile-time field-constant argument stays a constant in the body, as if written there.

An `@inline` call may also sit in **expression position**: embedded in arithmetic, as a store's RHS, or as a single-target `match` arm. A returned pointer or constant then materializes into a plain cell (free for a name, one `SET` for a constant, one `MUL` for a shifted pointer); a multi-cell `StackBuf` return still needs a `let` binding, since only a name can alias a cell run.

An `@inline` `match` arm expands into the dispatching frame like any other call site, specialized on its `Const` arguments, so it can take a `StackBuf` and write the caller's cells directly. The arms of one `match` share their local cells, one of them running.

Because the body runs in the *caller's* frame, a `Const` parameter whose `if`s fold (below) bakes straight-line, per-case code, the idiom for a `match` arm that must specialize on the arm value. The trade-off is frame cells: each call site gets its own copy, so `@inline` pays off for small, hot callees; inlining a large body at many sites grows the committed witness (more data memory), so it is opt-in, not automatic.

## Variables

Bindings are **immutable**: `x = e` names a fresh cell. Re-binding a name is allowed (it's a new cell; the old value is unaffected), but there is no mutation. Compound assignment (`+=`, `-=`, `*=`, `//=`, `%=`) is sugar for a re-binding: `x += e` desugars to `x = x + e`.

A name may not begin with `__`, nor a function's name contain it: those are the names the compiler generates (a loop's helper, counter and bound, a `Const` specialization). Nor may a binding, a parameter, a loop counter or a `lambda` parameter be called `GEN`, which is the generator wherever it stands: Python would read the binding instead.

A name bound to an integer literal (`x = 2`) additionally acts as a **compile-time index constant**, usable in stack indexes and slice bounds (see below). Any other re-binding clears that role.

Two families of binding are folded and carried **virtually**, costing no instruction until used as a value:

- **g-powers and shifted pointers**: a cursor like `s = s * GEN` or a pointer view `p = buf * GEN ** k`. The offset folds into the `DEREF` address of each access; only a scalar use materializes it.
- **field constants**: a value built from literals / `GEN ** k` by field `+` and `*`, e.g. a running weight `w = w * CHAIN_LENGTH` in an unrolled loop. The arithmetic that advances it is compile-time (zero instructions); each use is one `SET` of the folded constant.
A store into a stack cell is NOT virtual: `sa[k] = other` emits a write of the cell. If the cell already holds a value the store is the write-once equality *assertion* below, which is what makes `s[k] = <checked value>` pin a hint and a pre-written `keccak` output verify a digest; if it does not, the store is what gives the cell its value. The compiler tracks nothing to tell those apart, the machine's write-once memory being what distinguishes them. A store that is a plain copy into a cell nothing else in the frame writes is the exception: when `other` is a temporary of the frame, outside every run and hint, the copy pass (`src/opt.rs`) computes `other` into the cell itself and drops the copy, so the store emits nothing and the cell is still written once.

## Debugging

`print(expr)` / `print("label", expr)` displays a value at witness generation (prover side only, with no constraints and nothing entering the transcript). The label defaults to the argument's source text; output goes to stderr as `[print] label = ...`, showing the decimal reading for small integers, `g^k` when the value is a small g-power (both when they overlap: `8 (g^3)`), or `c2:c1:c0` hex otherwise, the high limb first. Each print costs one anchor instruction, so the witness differs from a print-free build: strip prints before benchmarking.

## Memory

All memory is **write-once**: a cell is set once; a second write of the same value is a no-op, of a different value a proof failure. This turns stores into equality assertions and is used throughout (publishing, `keccak` outputs). Reading a cell nobody ever writes yields an unconstrained value (zero in witness generation): don't. Nor use a value before the store that gives it has run: witness generation runs forward, so the use sees zero and the run is rejected. Loading it early is fine: `x = hb[i]` before `hb[i] = v` makes `x` equal to `v`, provided `x` is used after the store.

### `HeapBuf(n)`: heap buffers, indexed in the exponent

```python
buf = HeapBuf(4)      # fresh, disjoint region; `buf` is its pointer (a g-power)
buf[1] = 5            # m[buf·1]   is cell g^0
buf[GEN] = 7          # m[buf·g]   is cell g^1
v = buf[i]            # m[buf·i], i any runtime g-power (e.g. a loop counter)
buf[i * GEN] = v      # the next cell along
```

The index is a field element; cell `k` of the buffer lives at address `buf · g^k`. A read or store is one `DEREF`. A **runtime** index costs one extra `MUL` for the `buf·i` pointer, but a **compile-time g-power** offset (`buf[1]`, `buf[GEN ** k]`, or a cursor advanced by `× GEN ** m`) folds into the `DEREF`'s address immediate for free: no `MUL`, no `SET`, and the cursor arithmetic itself vanishes (so a `× GEN` walk over consecutive cells is zero instructions).

An **integer** index is rejected, other than `1`: a literal, a name bound to one, `const(...)`, `len(...)`, or integer arithmetic of those (`buf[4]`, `buf[2 * 2]`). As a field element `4` is `g^2`, so it would name cell 2, while the slice `buf[4:5]` starts at cell 4. Write `buf[GEN ** k]` for cell `k`; an index built from `GEN` is a g-power however it is spelled (`buf[GEN * 2]` is cell 2), and a constant array's element, `buf[NAME[i]]`, is the field value it holds, so an array of g-powers indexes their cells. A global constant is substituted as its literal, so one defined as `GEN ** 2` is the integer `4` here.

**Compile-time indices are bounds-checked.** When the whole index is a compile-time exponent and the pointer resolves to a declared `HeapBuf` (directly, or through shifted aliases like `row = buf * GEN ** k`), the compiler rejects `index >= size`, and the same for the spans of `hint_witness` and `keccak` slices. **Runtime** indices are not checked (their value is unknown at compile time): there the buffer remains a region convention, and a stray access surfaces at proving time as a write-once conflict or wild deref.

**Where a buffer is reserved.** The executor reserves memory with a bump pointer, and the proof's memory model (`formal/Proofs/lean_vm/LeanVM/Guest/Memory/Alloc.lean`) places each call's frame, then its `HeapBuf`s in the order it allocates them, then its callees' subtrees. So a `HeapBuf` that some run allocates after a call has its allocation hint moved to just before the function's first call (before the statement holding it, or the chain of `match`es, when the call is in a branch); no instruction changes, since the pointer is a fresh cell only the hint writes. One that no run allocates after a call stays where it is, such as one in a branch arm before the call, or in another arm of the call's branch. A buffer that moves must be allocated on every run that reaches it (not in an `if` or `match` arm, nor past a `return`), and its size must be a literal, a constant `GEN ** k`, or a cell written on every path to the call (an argument, a value a hint writes to the frame, or the result of an instruction there or in every arm of a branch there; a cell a `DEREF` only linked does not count): compute a size before the first call, or move the buffer and the code after it into a function of its own. Nor may a buffer that moves pass one that stays and that some run allocates before it, such as one before the call in its arm, or in another arm of the call's branch: the moved one would come first, so allocate the other before that statement too. Any other buffer is a compile error naming it.

### `StackBuf(n)`: frame-cell runs, indexed by compile-time integers

```python
sa = StackBuf(3)      # n consecutive cells of the current frame
sa[0] = 3             # direct frame cell: no DEREF, but the store is an instruction
sa[2] = sa[0] + sa[1]
x = 1
v = sa[x + 1]         # indexes: literals, literal-bound names, and + * // % of those
tg = [v, 7]           # list literal: an initialized StackBuf, one cell per element
```

A **list literal** `x = [a, b, …]` is an initialized `StackBuf`: it allocates one cell per element and writes each element in place, exactly the alloc-then-store idiom above, in one line. Elements are arbitrary runtime expressions; each write goes through the same stack-store path. It exists only as the RHS of a plain assignment inside a function; a *top-level* `NAME = [...]` is a constant array (see "Constant arrays"). The elements are lowered before the name rebinds, so `s = [s[1], s[0]]` swaps through the old binding.

Stack indexes and slice bounds are **compile-time integers**, and index arithmetic (`+ * // %`) is *integer* arithmetic (`x + 1` above is 2, `k // 2` floor-divides, `k % 2` is a remainder: index space, not the field, where XOR is what `+` means and `//`/`%` have no meaning at all: using one as a runtime field value is a compile error). Bounds are checked at compile time. A `StackBuf` name is a run of cells, not a scalar: using it as one is an error, and a `for` loop body that reads it captures it whole (see `mul_range`).

`p = addr(sb)` names the run's first cell as a **pointer** (`GEN ** k` times the frame pointer), so `p[i]` reads the same cells at a runtime index, `p` can be passed to a callee or stored, and `sb[k]` stays a direct frame cell throughout. Only valid as a whole right-hand side. It costs one materialization of `fp` per function (2 `DEREF`s, amortized with `if`'s; free in `main` and in loops with reserved frames), which is the price of the ISA having no fp-read. This is what lets a bit buffer live in the frame and still be walked by a `mul_range` loop.

A runtime index through such a pointer is unchecked, as on the heap, but it fails more quietly: every frame cell is a real cell, so `p[i]` with a hinted `i` reaches any of them and usually neither faults nor conflicts. The program owes the range check itself (`assert log i < n`) wherever `i` is not a loop counter the compiler produced.

### Slices: `buf[lo:hi]`

`buf[lo:hi]` names a run of cells (`hi` exclusive). A `keccak` operand spans exactly the cells its position takes (two, four for `tail`, thirteen for a state, and two or thirteen for `out`, two or three for a `keccak_row` placed write); `hint_witness` accepts any supported literal length. Two forms:

- **compile-time bounds** (integers, as for stack indexes): frame cells `base+lo .. base+hi` of a `StackBuf`, or heap cells `ptr·g^lo .. ptr·g^hi` of a `HeapBuf`, so `hb[2:4]` is the pair `g^2, g^3`;
- **runtime start, heap only**: `buf[i:i + k]` with a runtime g-power index `i` (e.g. a loop counter) and literal length `k` names the cells `buf·i`, `buf·i·g`, and so on; one `MUL` folds `i` into the pointer. The `hi` bound cannot be evaluated, only shape-checked: it must be syntactically `lo + k` (`buf[b * GEN ** 2 : b * GEN ** 2 + 2]` is fine). A `StackBuf` slice cannot have a runtime start: frame offsets are baked into the bytecode operands.

Note the two index spaces, consistent with plain indexing: compile-time bounds are integer exponents (`hb[2:4]` ≡ `hb[GEN ** 2 : GEN ** 2 + 2]`), runtime starts are g-power elements.

## Control flow

### `for i in mul_range(start, stop)`: loops in the exponent

```python
for i in mul_range(1, GEN ** 10):   # i = g^0, g^1, …, g^9
    buf[i * GEN * GEN] = buf[i] * buf[i * GEN]
```

The counter walks multiplicatively: it starts at `start`, advances by `×GEN` each iteration, and stops on reaching `stop` (exclusive). The start is a compile-time power of `GEN` (`1`, `GEN`, or `GEN ** k`); the stop is either compile-time too (an empty range compiles to nothing) or a **runtime** g-power element, e.g. a hinted count:

```python
hint_witness(nb[0:1], "n_blocks")
n = nb[0]
assert log(n) < 16       # the walk terminates only by REACHING the bound:
for j in mul_range(1, n):   # bound its log first, or it never does
    ...
```

A runtime bound is evaluated once at entry and threaded through the loop as an extra parameter (+1 argument per iteration call); entry itself is the same `!=` test, so a bound equal to the start runs zero iterations.

Lowering: the body becomes a tail-recursive helper function whose exit test is folded into the recursion's `JUMP` condition: one call per iteration, no separate is-zero gadget. Free variables of the body are captured **by value** as extra parameters; a `HeapBuf` pointer threads through, and a `StackBuf` as a run of parameter cells, one `MUL` per cell an iteration (every cell is read, so write them all before the loop).

The compiler reserves consecutive frames for a loop that has no early return and does not rebind its counter. Its back edge advances by the frame size and copies arguments directly into the next frame, while ordinary function calls and heap allocations remain disjoint from the reserved run. Each iteration still owns fresh write-once cells, so a pointer to an earlier iteration remains valid. Loops with an early return or counter rebinding keep incremental allocation.

The body is a function of its own, returning nothing, so a bare `return` inside it ends the **loop**, not the enclosing function: execution continues after the `for`. The counter advances from its value at the end of the body, so rebinding it moves the walk.

Apart from the counter, no name carries a value to the next iteration, and none carries one out of the loop. A name the body binds at its own level (an `unroll` body and a folded `if` included) is the body's own, unbound until the binding runs, so reading the enclosing value of that name first is rejected: carry state through memory, a `HeapBuf`. A binding in a runtime `if` arm ends with the arm, as everywhere, and the rest of the body still reads the enclosing value, unless that value is a `StackBuf`: one whose name the body binds anywhere it can run is not captured, since capturing it copies its cells each iteration.

### `for i in unroll(a, b)`: compile-time unrolling

```python
for i in unroll(0, 7):
    sb[i + 1] = sb[i] * GEN          # i is the integer literal of each copy

def chain(buf, n: Const):
    for i in unroll(0, n):           # a Const parameter as a bound
        keccak(buf[i * 2:i * 2 + 2], buf[i * 2:i * 2 + 2], buf[i * 2 + 2:i * 2 + 4])
    return
```

The body is replicated `b − a` times, at most `2^20`, with `i` substituted by each integer literal in turn, usable anywhere a literal is (stack indexes, slice bounds, `Const` arguments). Zero loop overhead: no call, no frame, no counter; the price is code size. Bounds are compile-time integer expressions, evaluated after `Const` specialization, so `unroll(0, n)` with `n: Const` works (unlike `mul_range`, whose bounds are parse-time literals). Every copy executes (this is straight-line code, not a branch), so bindings simply rebind, a fresh binding per iteration. The counter itself follows the rule of a `Const` parameter: it may be rebound at the body's own level, not inside a nested `if` or `unroll`.

### `if` / `elif` / `else`

```python
if x == GEN ** 3:
    r[1] = 5
elif x != y:
    r[1] = 7
else:
    r[1] = 9
```

Conditions are field-equality tests: `a == b` or `a != b` (there are no other predicates: order facts come from range-check asserts). The lowering is one `XOR` plus one conditional `JUMP` on it; the taken jump goes to whichever block the test doesn't fall into, so no negation gadget is needed. A `JUMP` condition must lie in `K`, so a runtime test needs `a + b` in `K`: both sides in `K` (g-powers, bits, integers below `2^64`), or words that differ only in their lowest limb. Two words that differ above it, such as digest halves, fail at execution with `JUMP condition is not a K-valued word`; `assert a == b` and `assert a != b` take any words. An `elif` is sugar for an `else` holding a nested `if`.

When **both sides are compile-time integers** (e.g. after a `Const` parameter is substituted, `if k % 2 == 0:`), the condition is known at compile time and the `if` **folds** to just the taken branch: no `XOR`, no `JUMP`, no `self-fp`. This is what lets an `@inline` function bake different straight-line code per `Const` value. A side whose integer reading and field reading disagree (`3 + 1` is the integer 4 and the field element 2) is **rejected** rather than folded either way, since the fold and a runtime test of the same condition would answer differently; write `if const(...)` below to decide it with integer arithmetic. Note that the rejection is per side, so it fires however the OTHER side is spelled.

Two write-once-flavored rules:

- **bindings made inside a branch are local to it**: the compile-time scope reverts at the join. Branches communicate through memory: only one branch executes, so both may write the *same* cell (`r[1]` above), and the join reads it.
- a cell nobody wrote (e.g. skipped-branch territory) stays unconstrained, the same rule as everywhere else in write-once memory.

Local jumps must carry the frame pointer, which the ISA cannot read directly; each branching function materializes its own `fp` once (2 `DEREF`s through a hinted address of its own cell; free in `main`, where `fp = g^0 = 1`).

### `match`

```python
r = match(log(x), range(0, 6), lambda j: f(j))
a, b = match(log(x), range(0, 2), lambda j: g(1), range(2, 6), lambda j: g(j))
```

The one dispatch construct. It matches the **log** of a g-power scrutinee against integer arms, which must cover consecutive integers from 0 (the dispatch table is dense; there is no default arm). Arm `j` is the lambda body with the parameter replaced by the **integer literal** `j`, usable as a field constant or a compile-time index, expanded at parse time over the contiguous `(range, lambda)` pairs, at most `2^16` arms. The whole call sits on one line, there being no line continuation. The scrutinee runs first, then the arm, fused or not.

Arms produce VALUES: every arm writes its results into the same cells, which is sound under write-once because exactly one arm runs. A target may be a name, bound after the join, or a **`StackBuf` element**, which the arms write into directly and which costs one instruction less than a name plus a store. The ABI returns into cells the CALLER picks, the same reason `sb[i] = f(x)` never needed a temporary, so reach for the element form wherever a returned value's home is a buffer slot. A target index must be a compile-time integer inside the buffer, both errors naming the line; a `HeapBuf` element is not a target, its cells not being frame cells. Multiple targets take a multi-return call as the arm body.

A branch body with statements in it goes in a function, and the arm calls it. A plain function fuses (below), so each taken arm still pays the shared frame's argument and return plumbing, and cannot take a `StackBuf`. An `@inline` one expands into the dispatching frame instead: no frame, no plumbing, and its `StackBuf` arguments alias, so an arm can hash or hint straight into the caller's buffers (`lx_group` in the guest, whose arms' `wots_chain` hashes write straight into the caller's `grid` and `vals`). The price is code size, a copy of every arm at each `match`.

**Lowering** reads the arm's entry from a *jump table* in memory and jumps there: `DEREF` slot `x` of the match's table, then `JUMP`, so a dispatch costs 3 cycles (with the `SET` of the join), independent of the arm count, and the arms sit anywhere, unaligned and of any length. Every `match` has its table, one cell per arm, in `main`'s frame, which sits at a fixed address (`fp = g^0`): slot `j` of a table at offset `t` is the cell `g^(t+j)`, which is `x·g^t` for `x = g^j`, one `DEREF` with `t` as its immediate. The program begins, before `main` and in its frame, by writing every slot, one `SET` each, so a program pays once for each arm in its bytecode, however often its matches run.

**Chaining.** Back-to-back `match` statements an `unroll` expands chain when every arm of both is an `@inline` call and the second's scrutinee is a variable or a compile-time `StackBuf` cell the first does not rebind: each arm of the first ends in the second's dispatch, and only the chain's last `match` has a join. Anything else lowers unchained.

**Soundness**: nothing in the dispatch bounds `x`, so a scrutinee outside `[0, n)` jumps to an arbitrary pc. A hinted value must be range-checked first (`assert log(x) < n`, 3 cycles), as in leanVM.

**Dispatched-call fusion.** When *every* arm is a call to the same function with identical runtime arguments (the common `lambda k: f(a, b, k)`, where only a `Const` argument varies), the compiler builds the callee frame **once** and the dispatch jumps straight into the selected specialization's entry, which returns past the join. Its table holds the callees' entries, shared by every fused call to the same callees, and the jump enters the callee's frame: the same 3 cycles instead of a full call, with no per-arm frame setup, call jump, or return jump. An `@inline` callee does not fuse: it expands, as above.

Statements without effect are rejected.

### `if const(...)`: a branch decided while compiling

```python
if const(level + 1 == DEPTH):   # decided now, with integer arithmetic
    tail = 0
```

Wrapping a condition in `const(...)` asks for the branch to be decided while compiling. Two things follow. The condition must be decidable then, so both sides must be compile-time integers, and a runtime one is an error rather than a silent fallback to a runtime test. And it is read with **integer** arithmetic, the regime a compile-time constant lives in, which is what makes `const(...)` the answer when a condition's two readings disagree (see "The field, and indices in the exponent").

A folded branch emits no test and no jump, and its body is straight-line code, so **its bindings outlive it** where a runtime branch's are branch-local. That is the other reason to reach for the wrapper: it states that the arm's bindings are meant to escape.

A plain `if` still folds on its own when both sides are compile-time integers and neither side's two readings disagree, so the wrapper is needed only where one does, where the condition is decidable only in the field (`GEN ** 3 == GEN ** 3`, which a plain `if` lowers to a real runtime branch), or where you want the compiler to insist.

### `const(...)` in a value position

```python
word = base + const((level + 1) * 2 ** 8) + tau   # (level+1)*2**8 as integers
```

The same wrapper, the same meaning: read this with **integer** arithmetic and emit the literal. It is needed because `+` in a value position is XOR, so `level + 1` with `level = 3` is 2 rather than 4, and silently: the value is well-formed, just not the one the arithmetic reads like. `-`, `//` and `%` have no field meaning at all, so `const(...)` is the only way to write them in a value position.

The inner expression must be a compile-time integer (a literal, a global constant, a `Const` parameter, an `unroll` counter, a name bound to one, a constant-array element, and `+ - * // % **` of those), and one that is not says so rather than falling back to a runtime computation. The result is one pooled `SET`, so a repeat costs nothing.

In a position that is ALREADY integer arithmetic (a size, a count, an exponent, a bound, a stack index, a global constant) the wrapper is transparent: it asks for the only reading there is, so it changes nothing and is allowed rather than redundant. Where it earns its keep is a value, a condition, and anywhere `-`, `//` or `%` has to appear.

The wrapper reinterprets the **operators**, not the leaves, and that is the whole of its meaning. Two consequences. A leaf whose own two readings disagree is rejected rather than silently read one way, so `n = 2 + 3` (the cell holds `2 XOR 3` = 1, the name's integer reading is 5) may not appear inside one: bind it in one regime and name that one. And the arithmetic runs on a leaf's **bit pattern**, so an element of a field-valued constant array is read as the integer those bits spell (one with a nonzero `c2` has none, and is rejected), which is not what field arithmetic on it would give: `const(TABLE[i] * 2)` doubles the bit pattern where `TABLE[i] * 2` is a field product.

## Assertions

### `assert a == b`

A proof-enforced equality: 1 cycle (`MUL b = a * 1` into `b`'s own cell, whose write-once double write is the assert). A `MUL` rather than an `XOR` into a zero cell, since the recursion guest fills the XOR table first.

### `assert a != b`

A proof-enforced inequality, in **3 instructions and no branch**: `XOR` for `x = a + b`, a prover-hinted `inv = x⁻¹`, then `MUL p = x·inv` and `SET p = 1`, where the write-once conflict is the assertion, exactly as for `assert a == b`. It is sound because `x = 0` forces `p = 0` whatever the prover hints, and `p` cannot then also be `1`; the hint needs no checking of its own, which is why an unconstrained value is safe here. Since there is no `JUMP` there is no self-frame or branch setup to amortize either. A compile-time assertion such as `assert 5 != 5` is rejected while compiling.

### Range checks: `assert log x < log Y` and `assert log x < k`

The *range check in the exponent*: proves `x ∈ {g^0, g^1, …, g^{k-1}}`, i.e. `log_g(x) < k`. A compile-time bound is either `log GEN ** k` or a plain integer exponent `k`, with `1 ≤ k ≤ 2^30`. The gadget is sound at every memory size, and complete at the memory an honest prover announces, which holds every cell the run touches, the complement `g^{k-1-e}` included, as long as the run's committed witness fits the `2^30` stack. Four memory columns fill the stack at `2^28` cells, so the other committed columns limit a run sooner. `log x` and `log(x)` both parse; the parenthesized form is the valid-Python spelling, and its parentheses must close the side: `log(x) * 2` is rejected, Python reading it as `2·log x`. A bare `assert x < y` is rejected: field elements have no order, only their logs do.

```python
assert log(x) < log(GEN ** 8)
assert log(x) < 8               # the same check
assert log(x) < log(n)          # n = g^k runtime: same gadget, +1 cycle
```

A **runtime** bound costs one extra `MUL` for `g^{k-1} = n·g⁻¹` and is otherwise identical, except that a small `k` becomes the program's to show: check the bound itself first, for example with `assert_gpow(n)`, which puts its log below the memory size, at most `2^30`. That check is not optional: without it `n` may be any field element and the check bounds nothing.

Cost: **3 cycles** (leanVM's DEREF range-check trick, in the exponent) plus one amortized `SET` per distinct bound per frame:

1. `DEREF` through `x`: the dereferenced address must be one of the memory's `2^h` g-power addresses, so the memory bus itself proves `x = g^e`, `e < 2^h`;
2. `MUL x·y` into the write-once cell holding `g^{k-1}`: the runner back-solves the complement `y = g^{k-1-e}` (the one unknown operand of a known product), and the double-write asserts `x·y = g^{k-1}`;
3. `DEREF` through `y`: bounds the complement; a "negative" `k-1-e` would wrap to `≈ 2^64`, far beyond any memory size, so together `e ≤ k-1`.

The two `DEREF` target cells are unconstrained touches, back-filled at the end of execution. If the exponent is at or past the bound, the complement is a negative power of `g` (`g^-1` when it equals the bound), and its `DEREF` returns an execution error during witness generation.

A runtime bound written `c * GEN ** j` with `j ≥ 1` needs no `g^{-1}`: its target `c·g^{j-1}` is built directly (no instruction at all for `j = 1`), so a loop that hoists `last = n / GEN` and checks `assert log x < log(last * GEN)` pays 3 cycles a check. `assert_gpow(x)` is step 1 alone, one `DEREF`: `x = g^e` with `e` below the memory size, a lower bound with no upper one, for walks whose offsets only move forward.

## K membership and packing

```python
assert_in_k(lo, hi)
```

`assert_in_k(a, b)` is the sole packing-related compiler intrinsic. It proves that both source memory words are in the base field GF(2^64) with one untaken `JUMP`: its condition is a known zero, while its destination and frame operands are `a` and `b`. Although neither value affects the successor state, both memory reads carry literal-zero upper limbs, so a source outside GF(2^64) cannot balance the memory permutation.

Packing is ordinary zkDSL built on that assertion:

```python
@inline
def pack64x2(a, b):
    assert_in_k(a, b)
    return a + 18446744073709551616 * b
```

The inline helper takes three cycles, one `JUMP`, one `MUL` and one `XOR`, and returns the packing `a.c0 + b.c0*y`, the word `(a.c0, b.c0, 0)`. Assignment-target lowering writes its return directly into the destination, including an already-written cell whose second write is an equality assertion. A caller needing only membership uses `assert_in_k` directly and pays no packing arithmetic.

The recursion transcript's challenge is the permutation output's first two cells read as words, `cell0 + y^2*cell1`: the extension field element `lane0 + lane1*y + lane2*y^2 + lane3*y^3`, with `y^3 = y + 1`. A guest reads it with one `MUL` and one `XOR`, and splits `cell1` only for a grind, whose proof of work is lane 3.

`hint_limbs(dest, value)` writes the first `len(dest)` (1 to 3) limbs of `value`, each as a `K`-valued word, into a `StackBuf`. It is untrusted advice: a caller binds the limbs with `assert_in_k` and by rebuilding `value` from them, which the uniqueness of `c0 + c1*y + c2*y^2` makes binding.

## KECCAK

```python
d = StackBuf(2)
keccak(a, b, d)                       # the hash of the 64 bytes (a, b): the digest, written in place
keccak(t[0:2], t[x:x + 2], t[4:6])    # slices of one large StackBuf
keccak(h[0:2], hb[0:2], hb[2:4])      # HeapBuf slices, input and output
keccak([tweak, pp], [word, 0], out, len=48)  # a 48-byte message, the padding in b's second cell

keccak_cells(run, out)                # the hash of the whole run, however many blocks
keccak_cells(run, out, len=292)       # run = StackBuf(19): the hash of its first 292 bytes
keccak_cells([w[3 * k] for k in unroll(0, 20)], out)  # scattered words, read where they lie

# A 304-byte hash in two calls: a block pair of seventeen cells, then the rest from its state.
st = StackBuf(13)
keccak_cells(pair, st, final=0)       # pair = StackBuf(17), two blocks, no padding
keccak_cells([18, 19], out, state=st)

# A duplex step (Fiat-Shamir): the eight message cells are lanes 0..16, lanes 16..25 are st's.
nxt = StackBuf(13)
keccak(rate[0:2], rate[2:4], nxt, tail=rate[4:8], state=st)
```

The hash is Keccak-256 (`keccak256::hash`), Ethereum's. A cell a `KECCAK` reads or writes is two lanes, in its limbs `c0` and `c1`, and its `c2` must be zero. A block is 136 bytes, 8.5 cells: block `k` of a message in consecutive cells is the nine cells from `17k / 2`, starting halfway into the first when `k` is odd. Each block is one `KECCAK`, which reads the block's nine cells in the cell layout of its parity and four capacity cells. A state is thirteen cells (`isa::STATE_CELLS`): its rate, lanes 0..17, in a cell layout, then its capacity, lanes 17..25, two lanes a cell. A block after the first continues the state of the block before it: the earlier `KECCAK` writes its whole state in the later one's layout, and the later one reads each message cell XORed into the state cell it lines up with (one `XOR` a cell, none for a literal zero cell) and the state's capacity cells. The compiler places the padding `0x01 ‖ 0^* ‖ 0x80`.

Both builtins are **statements**: they write into `out` the digest, a 2-cell run. `keccak(..., state=)` and `keccak_cells(..., final=0)` write the 13-cell state, its rate in the even layout, so its first two cells are the digest. A stack `out` is written in place; a heap one through a stack run of its own size, then copied.

`keccak(a, b, out, tail=, len=)` is one instruction, the hash of at most 128 bytes: the cells `a ‖ b ‖ tail` (two, two and four; `tail` omitted is none), and the message their first `len` bytes (a compile-time integer, by default all of them: 64 bytes without `tail` and 128 with). `state=` is the Fiat-Shamir sponge's overwrite step instead: no padding, the eight message cells are lanes 0..16 (zeros where missing), and lanes 16..25 are the state's, its cells 8 to 12, read in place from a 13-cell stack run or through one `DEREF` a cell from a heap run or a pointer to one. Keccak-256's rate is 17 lanes, 136 bytes, so lane 16 is rate to the hash; the transcript keeps it with the capacity, lanes 17..25, and calls lanes 16..25 its capacity.

`keccak_cells(cells, out, state=, len=, final=)` hashes a message of any compile-time length: `cells` is a run (a `StackBuf`, or a slice with compile-time bounds), a list of words, or a list comprehension `[e for k in unroll(lo, hi)]` (its bounds compile-time integers once `Const` parameters are substituted, expanded into the list of `e` at each `k`, at most `2^20` words), and the message is their first `len` bytes (all of them by default, fewer than `2^32`). Words named in a list are read where they lie. `state=` continues a hash at a block boundary from its 13-cell state (a run, or a pointer to one), its rate in the even layout: what a runtime loop absorbing a block pair a frame needs. `final=0` absorbs the cells zero-extended to whole blocks, with no padding, and writes the state into a 13-cell `out`: the start of a hash continued later, or a bare permutation.

`keccak_row(cells, out, cap=, x0=, x1=, <flags>)` is one `KECCAK` with every operand and flag of `isa::KeccakFlags` named, and no padding added: `cells` the nine message cells as a list (a literal `0` the shared zero cell, the 5th to 8th read as a run), `out` the stack run the flags write (`KeccakFlags::written`: 13 cells under `state`, in the layout `out_odd` names, 2 under `two`, a placed write's 2 or 3), `cap=` the four capacity cells, a run (the shared zero run by default), `x0=` and `x1=` the two value slots, each a run of two cells or a list of two words gathered as `tail` is (`[0, 0]` the shared zero run, `[1, 0]` the padding run; the shared zero run by default), named only under `val`, since without it both slots must read zero. The flags are compile-time keywords: `odd`, `out_odd`, `val`, `state`, `two` (0 or 1) and `place=o` (an even byte offset below 16), exactly one of `state`, `two` and `place`. The compiler rejects a flag combination the verifier rejects (`verifier::keccak_flags_are_valid`). `val` (an even row) reads input bytes 42..62 from `x0` and 62..82 from `x1`, each slot holding a 20-byte value at its bytes 0..20 and zero at 20..32, and the message cells hold zero there: message cells 3 and 4, wholly value bytes, must each be a literal `0` or a frame cell the function stored a literal `0` into (`z[k] = 0`), else the compiler rejects the row. The check is flow-insensitive: a store before the row counts in whichever branch it sits, so it does not show that the run wrote the cell. A run whose row reads a nonzero cell there fails in the executor, and one that reads an unwritten cell fails to prove (`ProveError::UnconstrainedReads`). `place=o` writes the output's first 20 bytes at bytes `o` to `o + 19` of `out`'s two cells (three when `o` is 14) and asserts nothing of their other bytes, which keep what the cells hold (the VM specification in `doc/leanvm`). In a cell nothing wrote before, those bytes are zero when the program runs but the prover's in a proof, and no instruction reads them, so the prover's check that nothing reads an unwritten cell (`Execution::unconstrained_reads`) does not see them. The program must pin them: never read such a cell, read it only as a `val` slot of a value placed at byte 0 (the row pins the slot's bytes 20 to 32 to zero), or write the cells whole with a value the program computes. If that whole write is a hint, the kept bytes are only as pinned as the hinted value, which falls under the rule for hints ("Hints", below).

The padding's first byte goes where the message ends and its last byte at the end of the last block: into a constant cell it folds, into a cell the program wrote it costs one `XOR`. A cell wholly past `len` must be a literal `0`, or the compiler rejects it; the bytes past `len` in the cell where the message ends must be zero, which the circuit does not enforce.

Each `KECCAK` reads four independently addressed cells (`m0` to `m3`), a 4-cell run (`tail`), one cell (`b8`), a 4-cell run (`cap`) and two 2-cell runs (the value slots, the shared zero run outside `keccak_row`), and writes the cells its output asks for. A zero `tail`, a padded `[pad, 0, 0, 0]`, a fresh hash's zero `cap` and a slot `[0, 0]` or `[pad, 0]` come from one five-cell run `[pad, 0, 0, 0, 0]`, set once per runtime path of a function (reverted at a join like every lazily-set constant) and never left unwritten, since an unwritten cell is the prover's to choose.

Operands:

- **words written as a list**, `keccak([a, b], [c, d], out)`, are named directly and allocate nothing: the opcode addresses `m0` to `m3` and `b8` independently, so words that live in different places never have to be gathered into a consecutive run;
- **stack operands** are read in place, at zero copies; a self-hash `keccak(h, h, out)` names one 2-cell pair as both inputs;
- a block's cells 4 to 7 are one opcode offset, `tail`, and so must be consecutive: cells that are not are copied into a fresh run, one instruction a cell;
- **heap slices** are bridged through the stack: +1 `DEREF` per heap cell, a heap `state` and a heap `out` included, which is what lets a loop frame carry a hash's state to the next through a heap chain.

If `out` was already written, the statement *asserts* the result equals it, write-once turning the hash into a verification, which is exactly what a signature verifier wants.

The permutation is proven by a GKR over the Keccak rounds (the prover's `keccak_gkr`); one instruction is one permutation.

## Hints: `hint_witness(dest, "name")`

```python
sb = StackBuf(2)
hint_witness(sb, "r")        # fill the whole StackBuf
hint_witness(hb[0:3], "h")   # or any StackBuf/HeapBuf slice (any length)
assert log(sb[0]) < 8        # hinted values are UNCONSTRAINED: pin them down
```

A single hinted value needs no destination at all:

```python
m = hint_witness("m")        # one value, bound to a name
assert log(m) < 8            # still unconstrained: pin it
```

which is the one-line form of allocating a `StackBuf(1)`, filling a slice of it, and reading the cell back out, and costs exactly the same (nothing). Everything below about a stream's entries applies to it: each such binding pops one entry, whose length must be 1.

Prover-supplied data (leanVM's `hint_witness`): a stream is a sequence of **entries**, one slice of values per `hint_witness` call, and the same symbol may be hinted many times. Each call pops the stream's next entry (whose length must match the destination run) and writes it into `dest` through the hint mechanism, at **zero cycles**. The values are completely unconstrained; the program must constrain them itself (asserts, range checks, hashes): an unconstrained hint consumed by anything security-relevant is a critical vulnerability. Runtime-start heap slices (`buf[i:i + k]`, `k` a literal) work too. A stream's name is a non-empty string with no whitespace.

The prover takes the streams beside the program, as its `witness` argument of `(name, entries)` pairs (`entries: Vec<Vec<extension-field>>`); test programs declare them as annotations, one line per entry, and repeated lines with the same name are its successive entries:

```python
# witness r: GEN ** 5, 12
# witness r: 9
```

### Computed-advice hints

Five builtins have the prover compute the values at witness generation instead of popping a stream entry. Like `hint_witness`, the results are completely unconstrained: the program must re-verify them in-circuit.

- `hint_decompose_bits(bits, value, nbits)`: writes the low `nbits` bits of `value` (at most 192, `c0` first) into the buffer `bits`, one field element (`0`/`1`) per bit.
- `hint_decompose_bits_exponent(bits, x, nbits)`: writes the `nbits` bits of the exponent `n` where `x = GEN ** n` into `bits` (a bounded dlog at witness generation). `nbits` is at most 40, which bounds that search.
- `hint_decompose_digits_exponent(dest, x, nbits, ndigits, digit_bits, start)`: writes `GEN ** d_j` for the `ndigits` base-`2^digit_bits` digits `d_j` of `n >> start` into `dest`, where `x = GEN ** n` and `n < 2^nbits`, `nbits` at most 40; `start` is an integer or a runtime g-power.
- `hint_windows_exponent(dest, value, start, width, count[, at])`: writes `count` windows of `width` bits of `value`, from bit `start` on, into `dest` from cell `at` (default `0`), each as `GEN ** n` for `n` the integer its bits spell. The windows lie inside the word's 192 bits, each of 1 to 16. Each window wants a range check before it is used.
- `g = hint_log2_ceil(bits, nbits, floor)`: returns `GEN ** log2_ceil(v)` for the value `v` held bitwise in the `nbits`-bit buffer `bits`, floored at `floor`, `nbits` at most 128.

`bits` is a `HeapBuf` or a `StackBuf` (of at least `nbits` cells). Prefer the `StackBuf`: a frame cell is addressed directly, so `bits[i]` at a compile-time index is free where a heap read is a `DEREF`, and the booleanity pin `bits[i] = b * b` is then one `MUL` rather than a `MUL` and a `DEREF`. Use `addr` below where the run must also be indexed at runtime or reached from elsewhere.

## Cost cheat sheet

| construct | instructions |
|---|---|
| `x = <literal>` / `GEN ** k` | 1 `SET` |
| `a + b` | 1 `XOR` |
| `a * b` | 1 `MUL` |
| `a / b` | 1 `MUL` (write-once back-solve; division by zero is undefined) |
| heap read / store `buf[i]` | 1 `DEREF`; +1 `MUL` for a *runtime* index (a compile-time g-power offset folds into the `DEREF`, for free) |
| stack read `sa[k]` | 0 (direct cell addressing); a *store* is 1, like any other write |
| `assert a == b` | 1 `MUL` (+ 1 `SET` amortized per frame for the one cell) |
| `assert a != b` | 3 (`XOR`, `MUL`, `SET`), no branch, one hinted inverse |
| `assert log x < k` | 3 (+1 `SET` amortized per bound per frame; a runtime bound costs 1 `MUL` instead) |
| `if a == b: …` | 3 (+2 to skip a non-empty `else`; +2 amortized `self-fp` per branching function); **0 if the condition is compile-time** |
| `… = match(log(x), …)` | ≈ 7 for the dispatch + the arm; results written into the targets directly. Uniform-call arms (`lambda k: f(a, b, k)`) **fuse**: one shared frame + dispatch to entry, each arm just `SET`+`JUMP`; `@inline` arms run in place, with no frame |
| function call | ≈ `n_args + n_returns + 4` (0 when the callee is `@inline`) |
| `mul_range` iteration | body + ≈ 1 `MUL` + 1 `XOR` + call overhead |
| `unroll` iteration | body only (compile-time replication) |
| `keccak(a, b, out, ...)` | 1 a block; plus five `SET`s once per frame for the padding run, one `XOR` a nonzero message cell of a block after the first (and a copy for a zero cell 4 to 7 beside a nonzero one), one `XOR` for a padding byte in a program cell, +1 `DEREF` per heap cell, +1 `MUL` per runtime slice start |
| `keccak_row(cells, out, ...)` | 1, plus `keccak`'s operand costs (a copy per cell of a run that is not consecutive, +1 `DEREF` per heap cell) |
| `hint_witness(dest, "name")` | 0 (+1 `MUL` for a runtime slice start) |

Every cost above is the FIRST occurrence. Two identical pure operations in one function share one cell and the second is free, so `hb[i]` twice, or `row[i]` where `row = hb * GEN ** 2`, costs one pointer `MUL` between them. The sharing stops at a branch: a cell whose instruction sits inside an `if` is not reused after the join, because the other path leaves it unwritten and therefore prover-chosen.

## Example

Fibonacci in the exponent (`tests/programs/fibonacci.py`): `fib[g^k]` holds `GEN ** F_k`, so one field `MUL` is one Fibonacci step.

```python
# public_input: GEN ** 89, GEN ** 89
from snark_lib import *


def main():
    fib = HeapBuf(12)
    fib[1] = GEN ** 0  # F_0 = 0
    fib[GEN] = GEN     # F_1 = 1
    for i in mul_range(1, GEN ** 10):
        fib[i * GEN * GEN] = fib[i] * fib[i * GEN]
    out = fib[GEN ** 11]
    assert out == GEN ** 89  # F_11 = 89
    assert log(out) < log(GEN ** 128)
    p = GEN ** 0
    p[1] = out
    p[GEN] = out
    return
```

## Not (yet) supported

Mutable variables; conditions other than field (in)equality; `match` default and non-contiguous arms; multi-file imports; `Const` parameters as `mul_range` or range-check bounds (a substituted literal is a bit-pattern element, not the g-power a bound needs); runtime slice starts on a `StackBuf`; precompiles beyond `KECCAK`.

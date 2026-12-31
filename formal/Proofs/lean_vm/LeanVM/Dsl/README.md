# The guest language (leanVM)

The guest, the recursive verifier the prover runs, is written in Lean, as a DSL embedded in Lean: a guest function is a term of the builder monad `B` (`formal/Proofs/lean_vm/LeanVM/Dsl/Builder.lean`), and elaborating it gives the core IR the back end compiles (`formal/Proofs/lean_vm/LeanVM/Compiler/`), with the allocation trace placement follows. Compile-time evaluation is Lean's, and the end theorems are about the compiled bytecode. The target is the leanVM ISA: six instructions (`XOR`, `MUL`, `SET`, `DEREF`, `JUMP`, `KECCAK`) over the binary field GF(2^192), with write-once memory and all indices carried "in the exponent" as powers of a fixed generator. For the VM and the proving system, see [`doc/leanvm/main.tex`](../../../../../doc/leanvm/main.tex).

Where things are:

- the guest: `formal/Proofs/lean_vm/LeanVM/Guest/Program/`, one module per section, its configuration `Guest/Program/Config.lean` (each placeholder the prover computes, `crates/aggregation/src/placeholders.rs`'s `placeholder_map`, read from the generated `Guest/Data/Placeholders.lean`, and the guest's own constants), its function list `LeanVM.Guest.Program.program` (`Guest/Program.lean`);
- the builder: `LeanVM/Dsl/` (`Builder`, `Control`, `Mem`, `Hints`, `Keccak`, `Fold` for constant folding, `Placement` for where a `match`'s values go, `Notation` for the surface syntax this guide describes), and `Dsl/Program.lean`, which elaborates a function list in the compiler's order (`assemble`);
- test programs: `formal/Proofs/lean_vm/tests/LeanVMTests/Programs/` (`Basic.lean` the compiler's test programs with their public input and witness streams, `Vm.lean` the VM's and the prover's, `Chain.lean` the verifiers' fixture), compiled by `lake exe guest-backend export programs` into `crates/prover/lean_vm_core/tests/compiled/` (`<name>.txt`, `<name>.inputs`);
- what runs them: `crates/prover/lean_vm_core/tests/suite/`, which runs and proves the compiled test programs, and `isa::disassemble`, which `DBG_DISASM` prints the guest's bytecode with.

After a change to the guest, `formal/Proofs/lean_vm/scripts/regen-guest.sh` writes the compiled guest (`guest/compiled.txt`, not committed), its hash and its sources' (`guest/digests.txt`, committed: the build embeds no other compiled guest) and every file derived from it (`formal/AGENTS.md`, "Changing the spec").

## The field, and indices in the exponent

`K = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)` and `E = K[y]/(y^3 + y + 1) = GF(2^192)`, a word `c0 + c1*y + c2*y^2` with `c0, c1, c2 ∈ K`.

Machine **words** (a memory cell, an immediate, a hashed value) are elements of `E`. **Addresses**, the program counter, the frame pointer, the `JUMP` condition and the read counters live in the subfield `K`. There are no runtime integers:

- `+` is field addition, bitwise **XOR** (`x + x == 0`); `*` is multiplication in `E`; `a / b` is one `MUL` whose quotient the prover solves for (`quotient · b == a`, so never divide where both can be zero);
- `GEN` is the generator `g = x` of `K^×`, and `GEN ^ k` the constant `g^k` (`Ex.g k`). A logical index `i` is carried as `g^i`: incrementing is one multiplication by `GEN`, and memory addresses are g-powers;
- a number in a runtime expression is the word whose three limbs the bits of `n < 2^192` spell, so `5` is `1 + x^2`, `4` is `x^2 = g^2`, `2^64` is `y` and `2^128` is `y^2`; `gpowE k` is `g^k` as a word, `lit n` the word of `n` (in data such as a test program's public input).

Compile-time arithmetic is Lean's: a size, an offset, a loop count or a `Const` argument is a Lean `Nat`, folded by Lean, and a constant word is a Lean `E`. A `Nat` is never a word unless the program says which word.

## Reading and writing a guest function

This is the style guide for authors and reviewers. The forms below are the guest's notation (`formal/Proofs/lean_vm/LeanVM/Dsl/Notation.lean`, whose module doc says what each one elaborates to); every one is the builder call it abbreviates, in the same order, so a rewrite in the notation compiles to the same bytecode. The guest is `Guest/Program/*.lean`; `MerklePaths.lean` (`verifyMerkleCap`), `LeanXmss.lean` and `StatementsAndClaimLists.lean` (`listSplit`, `claimListLast`, `claimListDigest`) are the models to follow; the test programs (`formal/Proofs/lean_vm/tests/LeanVMTests/Programs/`) are smaller examples.

### Compile time and run time

Two kinds of values meet in a guest function, and the notation keeps them apart:

- **Compile time** is Lean: a `Nat` (a size, an offset, a loop count, a function's compile-time parameter), an `E` (a field constant), a `Bool`. A Lean `for` over a `Nat` range is unrolled (`unroll`), a Lean `if` on a `Nat` or `Prop` chooses code, a Lean `let mut` is a compile-time accumulator. Nothing of this is in the bytecode except the code it chooses.
- **Run time** is the VM: a `Word` (`Var .word`, a cell's value), a frame run `List V` (`StackBuf`), a heap pointer (`Word`, `HeapBuf n`, `Shifted`), an expression `Ex` over them, lowered where it is used (`val e`; `fold e` keeps a constant an `FW`). Branches, loops, `match` and dispatch on runtime values are written `vm_if`, `for … in mul_range`, `vm_match`, `vm_dispatch`, and only those emit runtime control.

Mixing them is a type error: a runtime word has no decidable equality, so `if x == y` on words does not typecheck, and `vm_if` on a `Nat`, `Prop`, `Bool` or field constant is refused with a message saying to use Lean's `if`.

One trap stays, and a reviewer checks for it: in a runtime expression, `+` and `*` are the field's, and Lean coerces each `Nat` leaf of the expression to a word. With compile-time `base`, `j` and `stride`, `x + (base + j * stride)` adds words by `XOR`, not the integer `base + j·stride`. Compute integers in a `let` (`let tag := base + j * stride`, then `x + tag`) or ascribe them (`(base + j * stride : Nat)`). Likewise `2 ^ 64` in a runtime expression is `g^64` computed in the field; the word `y` is `(2 ^ 64 : Nat)`. `GEN ^ k` is the exception: its exponent is a `Nat` (`Ex.g k`).

### Functions

```lean
/-- What it checks, what it takes, what it returns. -/
guest_fn verifyMerkleCap (depth : Nat) (cap flags : Word) : Word × Word := do
  …
  return (runs[0], runs[1])
```

- A `Nat` parameter is compile time: `verifyMerkleCap` is a family, one guest function per argument, named by its arguments (`verify_merkle_cap__L4` for `verifyMerkleCap 4`, `instName`). The core name is the Lean name in snake case (exact for every guest function); `guest_fn f named "core_name" …` overrides it. A new root must be listed in `Guest/Program.lean`'s `roots`, a new family in its `families`; `Program.close` finds their members.
- Every other parameter is a runtime argument: `Word`, `Shifted` or `HeapBuf n` take one cell, `StackBuf n` takes `n` (bound as the frame run, `List V`).
- The return type says the returned cells: a `Word` is copied into its cell, an `Ex` is written into it (its instructions run as the return writes it), `Unit` returns nothing. `return (a, b)`; a guest function that returns early at run time writes `vm_return x` inside a `vm_if` (a Lean `return` in a branch's block leaves the block, not the function).
- Calling it: `let (root0, root1) ← verifyMerkleCap.call capDepth cap flags`, its runtime arguments any expressions. The return cells are allocated first, then the arguments are lowered left to right, then the call is emitted. A recursive or forward reference, or a function not written with `guest_fn`, is called by name: `call1 "geom" [x]`, `callN f [a, b] n`, `call_into f [a] cells` (into existing cells).
- An inlined helper, emitting into its caller's frame, is `inline_fn lxLevels (c0 tt : Word) (nodeTail dg cur sib q : List V) (w b : Nat) : Unit := do …`: an ordinary Lean function returning a `B` action, its parameters Lean values (a `List V` run, a `Word`, a `Nat`). A reviewer reads it as code pasted into the caller.

Every function and helper has a doc comment saying what it checks, its inputs and its outputs; the advice it reads and the check that pins each piece of advice are commented where it is not obvious.

### Memory

All memory is **write-once**: a second write of the same value is a no-op, of a different value a proof failure, so a write to a cell already written is an equality assertion. Guest code uses this on purpose: `verifyMerkleCap`'s hashes write each node's digest where the hinted digest already is, which asserts it; a `vm_match` target that is an existing cell (`into hisW = [his[w]]`) makes every arm assert the value it writes. A cell nobody writes is unconstrained (zero in witness generation): never read one.

- **Frame runs** (`StackBuf`): `let runs ← B.stackBuf n`, `n` consecutive frame cells of the function's frame. `runs[i]` reads cell `i` (free), `runs[i] := e` writes it (one instruction), `runs[lo:hi]` is the slice, a hint's destination or a Keccak operand. An index or a slice past the run's end is a compile error. `B.addr runs` names a run as a pointer.
- **Heap buffers** (`HeapBuf`): `let p ← B.heapBuf n` (a `Word`), `B.heap n` (a `HeapBuf n`), `B.heapBufDyn size` (size in the exponent of a runtime value). Indices are in the exponent: `p[GEN ^ k]` is word `k`, one `DEREF` with the offset folded; `p[i]` for a runtime word `i` is the word at `p·i`, one more `MUL`; `p[GEN ^ k * i]` both. `p[i] := e` stores. Each access with a runtime part recomputes `p·i`, so a body that touches several words around `p·i` makes the pointer once: `let q ← val (fib * i)`, then `q[GEN ^ 2] := q[GEN ^ 0] * q[GEN]`. `p[lo:hi]` is the heap run of words `lo ..< hi` (a hint's destination, a Keccak operand or output). A `HeapBuf n` refuses a compile-time offset past its `n` words (a slice's end too); a `Word` pointer has no size to check.
- **Where a buffer is reserved.** The executors reserve memory with a bump pointer, and the memory model of the back end's proofs (`formal/Proofs/lean_vm/LeanVM/Core/Memory/Alloc.lean`) places each call's frame, then its `HeapBuf`s in the order it allocates them, then its callees' subtrees. So the back end moves the allocation hint of a `HeapBuf` some run allocates after a call to just before the function's first call (before the statement holding it, a branch or a chain of `match`es, when the call is in one), changing no instruction (`LeanVM/Compiler/Hoist.lean`). One that no run allocates after a call stays, such as one in a branch arm before the call, or in another arm of the call's branch. A buffer that moves must be allocated on every run that reaches the function's first call, its size known there: a `HeapBuf` some run allocates after a call inside a branch or past a `return`, one sized by a value computed after the first call, and one that would move ahead of a buffer that stays are compile errors; allocate it before the statement holding the first call, or move the code from it on into a function of its own.

### Advice and checks

Advice is what the prover writes; nothing constrains it until the program checks it, and a reviewer finds, for every piece of advice, the check that pins it.

- Advice reads: `let z ← hint_witness "da_challenge"` (a stream's next entry into a fresh cell), `hint_witness his "lx_index"` (into a frame run or a heap run), `hint_bits`, `hint_bits_exp`, `hint_log2_ceil`, `hint_limbs`, and the `B.hint*` forms the notation does not abbreviate (`B.hintDigitsExp`, `B.hintWindowsExp`). Every name starts `hint`. A stream's name is a non-empty string with no whitespace, one word of the hints' text form (the back end rejects others).
- Checks: `assert a == b`, `assert a != b`, `assert log x < n` (a range check at a constant bound), `assert log x < log b` (at a runtime bound `b`), `assert log x ≤ log b` (at the runtime bound `b` itself: `b` is lowered first, then `x`; write the bound `Shifted.of p` to read `p` as a pointer, which records its `use`), `assert_gpow x`, `assert_in_k a b`, and write-once writes. Range-check every hinted value used as a loop bound or a `match` selector first: nothing else bounds it.

### Runtime branches, `match` and dispatch

```lean
vm_if flags[GEN ^ node] == 0 then
  …   -- runs when the flag is zero
else
  …
```

- `vm_if a == b then … else …` tests `a + b = 0` (one `XOR`, one conditional `JUMP`); `== 0` tests `a` itself; `!=` swaps the blocks; `else` is optional. Each block is a scope of its own: a cell written only in one block is not reused after the join, and a compile-time `let mut` cannot be reassigned inside it (a type error).
- `vm_match log x into t = [_, _] with | 0 => … | 1 => …` runs arm `j` at `x = g^j` (so the selector is `log x`), through a jump table (3 cycles whatever the arm count); the arms are written `0, 1, 2, …` in order and there is no default. `for j < n => body` writes `n` arms from one body. `into t = [_, c]` names the targets, the cells every arm writes: `_` a fresh cell, `c` an existing cell (written again, so asserted); after the `match`, `t[0], t[1]` are its values.
- `let (a, b) ← vm_dispatch log x with j < n => f j (u, v)` is a `match` whose arm `j` calls `f j` on `(u, v)`, fused: the callee frame is built once. `f` is a `guest_fn` family; its values are returned as `f.call`'s. `vm_dispatch log x into t = [c, _] with …` writes existing cells among the targets, or calls a family not written with `guest_fn`. The selector `x` is a value, made before the arguments are lowered, as an unfused `match` runs its selector before the arm that makes them.

**Placement only.** Two things the back end needs about a `match` change where its values are placed, never what the program computes, and the notation infers both from the program's shape (`Dsl/Placement.lean`): a `match` followed in its block by another `match`, nothing emitted between them, is chained into it (each arm ends in the next dispatch); and the arms of a `match` that hash read the Keccak padding constants from cells set before the `match`, unless it is chained from the one before. A reviewer can ignore both; a rewrite that moves a statement between two matches changes the placement (and so the bytecode), not the meaning.

One shape the inference does not cover: a `match` whose arms do not hash but which sets the Keccak constants before its arms all the same (`open_stacked`'s `level_rate` match). Write `B.keccakConsts true` before the `vm_match`, with a comment saying why.

### Loops

```lean
for i in mul_range 1 (GEN ^ 10) carrying fib do
  let q ← val (fib * i)
  q[GEN ^ 2] := q[GEN ^ 0] * q[GEN]
```

- The counter walks `g^lo, g^(lo+1), …` up to the exclusive bound: the start is `1`, `GEN` or `GEN ^ k`; a bound written `GEN ^ k` is a compile-time count, any other bound a runtime word (range-check it first, or the walk need not end). A runtime loop whose bound is a constant is written `mul_range 1 (val (GEN ^ k))`.
- The body becomes a helper function with a frame of its own. `carrying a, b` lists the values it reads from outside (words, heap buffers, frame runs, `Shifted` pointers); they are passed by value, their cells made at the call in order, and rebound in the body under their own names (a `Shifted` pointer is materialized at the call, after the entry test, and is a word in the body). A body that reads a value of the enclosing function without carrying it is a compile error. Nothing carries a value out of the loop: results go through the heap.
- A compile-time loop is a Lean `for` (`for node in [1:nLeaves] do`), with no overhead.

### Keccak

`keccak a b out` is one `KECCAK`, the Keccak-256 of at most 128 bytes, with options `(tail := t)`, `(len := n)` (bytes), or with `(state := s)` (a thirteen-cell run, a heap run or a pointer to one) the Fiat-Shamir duplex step in overwrite mode, `out` thirteen cells; `keccak_cells cells out` a message of any compile-time length, one `KECCAK` a block, with `(state := s)`, `(len := n)`, `(final := false)`, and for SHAKE256 the padding's first byte `(pad := 31)` and `(out_odd := true)`, the thirteen-cell state in the odd layout. Both read 16-byte cells. A block is eight and a half cells: the cell an even block and the odd one after it share is split into its two halves, a hint and two instructions (`B.splitHalves`), each half a word of its own block, whose `KECCAK` pins it to 8 bytes. An operand is message words written `[pp, addr]` (a word, an `FW`, a number, `0` the padding run's zero, any other term an expression lowered before the hash, in order), a frame run (read in place) or a heap run (one `DEREF` a word). `out` takes the first 1, 2 or 13 cells of the state (a cell the digest's next 16 bytes); if they are already written, the hash is an assertion.

`keccak_row [w0, …, w8] out` is one `KECCAK` with every operand and flag named, and no padding: nine message words (a list shorter than nine is padded with the zero word; a run of nine cells is read in place), `(cap := run)` the four capacity cells (zero by default), a read layout and a write mode. A word holds at most 24 bytes, limb 0's first, and is zero past the bytes its layout gives it.

- The read layout cuts the block's 136 bytes into the words: none, the even layout (16 bytes a word, word 8 the last 8); `(odd := 1)` (word 0 the first 8 bytes, then 16 a word); `(head := 1)` (a 42-byte header in three words of 16, 18 and 8 bytes, four 20-byte values, the last 14 bytes, word 8 empty); `(packed := s)`, `s` one of 2, 6, 10, 14, 18 (word 0 the first `s` bytes, then 20 bytes a word, cut at the block's end).
- The write mode, exactly one: `(state := 1)`, thirteen words, the rate in the even layout, or with `(out_odd := 1)` or `(out_packed := s)` in that layout, then the capacity; `(two := 1)`, the output's bytes 0 to 31 in two words; `(value := 1)`, its first 20 bytes in one word; `(cut := t)`, `t` one of 2, 6, 10, 14, 18, its first 20 bytes in two words, `t` bytes then the rest. `out` is the frame run written, of 13, 2, 1 or 2 words. Every write is whole: a written word is zero past its bytes, and a write to a word already written is an assertion.

A byte offset `0` (`packed`, `out_packed`, `cut`) is no flag, so a layout computed at compile time is one statement. Options that are no valid combination, or another byte offset, are a compile error (`a KECCAK with no output`).

### Constants

A constant is a number (`1`, `tag`, `GEN ^ k`), set by one pooled `SET` where it is lowered; an `FW` accumulator starts as a number (`let mut digitProduct : FW := 1`). The builder folds: `x + 0` and `x * 1` vanish, a constant subexpression is computed by Lean, so code written once serves every compile-time argument.

A number in a product with a runtime value is read as an integer (`Ex.nat`): a power of two below `2^64` is the `g`-power `GEN ^ k`, which makes `x * n` the pointer `x·g^k` (`B.shifted`), not a `MUL` by the word `n`. A constant that multiplies a runtime word as a word is written `lit n` (`x * lit n`); in a sum the two are the same. Likewise a frame cell `r[i]` is a value that a `g`-power product shifts as a pointer: `GEN * r[i]` is `B.shifted`, and `GEN * Ex.v r[i]` multiplies the cell as a value (one `MUL`). A Nat-valued name in a Keccak message `[..]` is a constant message word (`ToMsg Nat`), not a cell: a constant the hash reads from a cell is bound first (`let one ← val 1`).

### What a rewrite keeps

The notation emits what the builder calls emit, and a rewrite must keep the bytecode. Only the compiled guest's source-line table (its `P` and `L` lines), and so `guest/digests.txt`, may change. So a rewrite keeps the order in which values are allocated and instructions emitted:

- a value computed before a call or a branch stays computed before it (`let one ← val 1` before `mix.call digest[1] one`, where the call would otherwise lower `1` after allocating its return cells);
- a pointer made once stays made once (`let q ← val (fib * i)`), and one made per access stays so;
- a run holds every cell it names: cells past those change nothing, as a cell nothing names takes no place in the frame.

To check a function while rewriting it, compare its elaboration with the old one's in a scratch Lean file: the renumbered core and the trace of `(f d).elab` (`Fn.renumber`, the `trace` field) must be equal for every reachable `d`; then run `formal/Proofs/lean_vm/scripts/compile-guest --digest`. `cargo test --release -p aggregation protocol_version_pins_the_guest` must pass: it pins the bytecode's Fiat-Shamir IV.

### Style

- One doc comment per function and helper: what it checks, its inputs and outputs. Advice and the check pinning it, commented.
- Names say what a value is: no `t0` temporaries, no `at'` (`at` is a Lean keyword: `here`, `slot`, `addr`).
- A value chosen at compile time is a value of the `if`: `let parent ← if r + 1 = LX_WINDOW then pure out else B.stackBuf 1`, not `let mut parent := default` assigned in both arms.
- No `let _ ← …; pure ()`: statements that return nothing are written as they are (`assert_gpow bigs`).
- A size is a formula exact for every reachable configuration, or the explicit values with a comment.

### Not covered by the notation

These stay builder calls, read as the builder's docs say: `B.hintDigitsExp` and `B.hintWindowsExp`, `B.addr`, returned values that are raw `Ret` actions (`.into w`), and a `vm_dispatch` whose family is not a `guest_fn` (its `into` form). A captured constant that must be materialized at the call is made a word with `val` before the loop; a `Shifted` pointer is carried as it is.

## Programs

A program is a list `(name, functions)`: `main` first, each entry a function with the `Const` instances it reaches. `Dsl.Program.assemble` elaborates every listed function, orders them as the compiler's queue does (the listed ones, then each one's callees in the order its body names them), names each loop helper `__loop{k}` in that order, and fails on a value a function uses and does not have, a callee nothing elaborates, a listed function nothing reaches, or two functions of one name.

## Public input

Memory cells `m[0]` and `m[1]` hold the two public-input words. A program publishes results by storing them through the pointer `g^0`, the write-once store asserting them against the public input (`publish` in `Programs/Support.lean`):

```lean
let p ← publicPtr  -- the pointer g^0
p[GEN ^ 0] := a    -- m[0] = a
p[GEN] := b        -- m[1] = b
```

A test program declares its public input and streams as Lean data (`TestProgram.publicInput`, `streams`), written beside its compilation as `<name>.inputs`.

## Assertions

| construct | cost | meaning |
|---|---|---|
| `assert a == b`, `B.assertEq` | 1 `MUL` | write-once double write |
| `assert a != b`, `B.assertNe` | 3, no branch | `x = a + b`, a hinted inverse, `x · inv = 1` |
| `assert log x < n` | 3 (+1 `SET` per bound per frame) | `x = g^e`, `e < n`, by two `DEREF`s and the complement's `MUL` |
| `assert log x < log b` | 4 | the same at a runtime bound `b = g^n`: check `b` itself first (`assert_gpow`) |
| `assert log x ≤ log b` | 3 | `x = g^e`, `e ≤ n`, at a runtime bound `b = g^n` |
| `assert_in_k a b` | 1 untaken `JUMP` | both words in `K` |
| `assert_gpow x` | 1 `DEREF` | `x = g^e` with `e` below the memory size |

A failed assertion stops witness generation, which reports its function and the Lean file and line of the statement that emitted it: the guest's `do` blocks record every statement's position (`LeanVM/Dsl/Lines.lean`, in the namespace `LeanVM.Guest.Program`), and a test program marks a line by hand (`B.line 5`).

## Cost cheat sheet

| construct | instructions |
|---|---|
| a constant word, `GEN ^ k` | 1 `SET` (pooled: once per scope) |
| `a + b` | 1 `XOR` |
| `a * b`, `a / b` | 1 `MUL` |
| heap read or store | 1 `DEREF`; +1 `MUL` for a runtime index |
| frame read `r[k]` | 0; a store is 1 |
| `vm_if` | 3 (+2 to skip a non-empty other block) |
| `vm_match` | about 7 with the join; `vm_dispatch` arms just `SET` and `JUMP` |
| function call | about `n_args + n_returns + 6` |
| loop iteration | body + about 1 `MUL` + 1 `XOR` + the call |
| `keccak`, `keccak_row` | 1, plus the padding run once per frame, 1 `XOR` per nonzero cell of a later block, 1 `MUL` and 1 `XOR` per cell two blocks share, 1 `DEREF` per heap cell |
| a hint | 0 |

## Example

Fibonacci in the exponent (`fibonacci` in `Programs/Basic.lean`): `fib[g^k]` holds `g^F_k`, so one `MUL` is one step.

```lean
def fibonacci : TestProgram where
  name := "fibonacci"
  publicInput := [gp 89, gp 89]
  program := [("main", [mainOf do
    let fib ← B.heap 12
    fib[GEN ^ 0] := 1
    fib[GEN] := GEN
    for i in mul_range 1 (GEN ^ 10) carrying fib do
      let q ← val (fib * i)  -- fib[i·g^2] = fib[i] · fib[i·g], the pointer fib·i made once
      q[GEN ^ 2] := q[GEN ^ 0] * q[GEN]
    let out ← val fib[GEN ^ 11]
    assert out == GEN ^ 89
    assert log out < 128
    publish out out])]
```

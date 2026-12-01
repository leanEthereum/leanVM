# The heap framework (batch F1)

Branch `formal/rv64mc-heap-h0`. This document is design: statements and the written argument the proofs will follow. What is machine-checked is named by its Lean declaration; everything else is argued here and becomes a proof obligation of the pilot (`campaign/briefs/taskP0.md`) or of the phase after it. `H = 0x78000000 - 0x20000000 = 1,476,395,008` bytes. Inputs are fewer than `2^24` words, and the claim is no heap exhaustion on **decodable** inputs (section 4.4).

## 1. What is proved (all under `Rv64mc/Heap/`, axioms at most `propext`, `Classical.choice`, `Quot.sound`)

| module | content |
| --- | --- |
| `Llff.lean` | linked_list_allocator 0.10.6 transcribed: `splitHole` (`split_current`), `firstFit`, `HoleList.allocate`, `deallocate` with `insertWalk`, `mergeNext`, `checkMergeTop/Bottom`, `LHeap` (`Heap` with `used`), the guest's `galloc`, `gdealloc`, `grealloc`, and `HolesAt` (the headers in memory) |
| `Canon.lean` | the canonical form `Canon l live` (holes are exactly the heap minus the blocks in use, sorted with strict gaps, 8-aligned, at least 16 bytes): `canon_init` (and `canon_init_guest` at the guest's heap), `allocate_canon` (any power-of-two alignment), `deallocate_canon` (a block in use is freed without panic), `deallocate_free`, `firstFit_spec` |
| `Bound.lean` | the top `HoleList.hi` is the least bound of the blocks in use (`Canon.hi_le`, `Canon.stop_le_hi`); the vtop rules `Canon.alloc_hi` (an allocation of `s` raises it by at most `s`) and `Canon.dealloc_hi` (a free never raises it); `Canon.alloc_le_suits`, `Canon.region_in_hole`, `Canon.freed_suits`; `Canon.alloc_ok` (no failure while `hi + s + 16 ≤ end`); `copyLoop_hi` |
| `SortLoop.lean` | `Canon.alloc_free`, `Canon.alloc_le_region`; `sortLoop_hi` (`τ + 3S + 2072`, any number of passes, `S ≥ 2056`, any input copy); `sortLoop_vtop` (`τ + k (2056 + S)`, any `S`) |
| `Budget.lean` | the parametric block bound and the checked maximum over every valid bytecode (section 3) |
| `Frame.lean` | the contract shape (section 5) |

## 2. The loops (review M1)

- **The copy loop.** `copyLoop_hi` covers "allocate a copy of `S`, free the old one", repeated `k` times, with an input block whose size suits `S` (`suits x.size S`: equal, or at least `S + 16`). It is the shape of the first pass's input, the `Filter` collect's `16 * cap` buffer: `cap` is a power of two at least `m`, so `16 * cap` is `S` or at least `S + 16`. The top stays at most `τ + S`.
- **The sort loop.** `group_by_word`'s eight passes are `sortLoop S 2056 align 8 l x`. Each pass allocates `starts` (2056 bytes), then the copy (`S = 16m`), frees `starts`, then frees the old copy, in the order `crates/verifier/src/bytecode.rs` makes them.
  - For `S ≥ 2056` (at least 129 pairs) and any input block: `sortLoop_hi` gives a top of at most `τ + 3S + 2072` after every allocation, and the final copy ends there.
  - For every `S`: `sortLoop_vtop` gives `τ + k (2056 + S)`, at most `8 * 4104 = 32,832` for the eight passes when `S < 2056`.
  - The bound the budget charges is `max (3S + 2072) 32832` for `m ≥ 1`.
- **Open: the `2S` form.** `τ + 2056 + 2S` is the measured worst case: hill climbing by H0 and by the review, and an exhaustive scaled search with 3.9M states. It would save 262,144 bytes on each of 416 blocks (109 MB). It is not proved: the proof needs to know which hole `starts` spoils, and holes of `S + 8` bytes defeat a simple invariant. The `3S` form fits (section 3), so `2S` is not on the critical path.

## 3. `Bytecode::new`'s bound over every valid bytecode (review M2)

### 3.1 One block, parametric

`block_members(block)` of a block of `L` words, `m` of them nonzero, `d` distinct, allocates in this order:

1. `group_by_word`'s `Filter` collect of `(u64, u16)` pairs: capacities 4, 8, ..., `cap(m) = max 4 (np2 m)`, 16 bytes each, each growth a new buffer (the default `realloc`).
2. The eight sort passes.
3. The grouping loop: per new value, `vec![position]` (2 bytes, 16 rounded), then possibly `members`' growth (32-byte elements, capacities 4, ..., `cap(d)`).
4. Per repeated position, the position vector's growth: capacities 1, 4, 8, 16, ...; with `c` positions it allocates `f(c)` bytes in all: 16, 32, 48 for `c = 1, 2, 3..4`, and `2^(k+2) + 16` for `c` in `(2^(k-1), 2^k]`. Since `f(c) ≤ min(16c, 8c + 24)`, the total over the values is at most `min(16m, 8m + 24d)`.
5. Then `pairs` is dropped.
6. `block_members`: `order` (`8d`), the second `counting_sort`'s `starts` (`8 (L + 2)`), its `sorted` (`8d`), the drop of that `starts`, and the result (`32d`).
7. Then the drops of `sorted` (into the result's iterator), `order` and `members`.

Charged by the vtop rules (`Canon.alloc_hi`, `Canon.dealloc_hi`), with the sort loop charged by section 2:

```
blockBound m d L = 0                                                       if m = 0
                 = (32 cap(m) - 64) + max (48m + 2072) 32832 + (64 cap(d) - 128)
                   + min (16m) (8m + 24d) + 2 alignSize (8d) + 8 (L + 2) + 32d   otherwise
```

This bounds the top above the call's entry top during the call, and the end of every block the call leaves live. A block with no nonzero word allocates and frees only `starts` buffers: drift `0` (`Canon.hi_le`), peak `8 (L + 2)`.

- **Checked against the native traces** (`runH0/sim`, mode `param`, `m` and `d` read off each block's trace): every block of all 34 inputs, the 11 adversarial R0 inputs, the 9 production fixtures, 13 generated profiles and `junk:complete-k8-19`, has peak and drift within `blockBound`. The closest any block comes is 16,848 bytes.
- **The free block:** `blockBound 16384 16384 16384 = 3,540,840` (`blockBound_free`). The sum the review recomputed, 3,278,872, was H0's closed form at `2S`. H0's 3,278,862 was an addition error. Both are superseded.

### 3.2 The classes

`is_valid_encoding_of_a_leanisa_program` constrains every instruction `pc`:

- slots 0 to 2 are zero;
- slot 3 is `1 << op` for some `op ≤ OP_KECCAK = 5`, so it is nonzero and holds at most 6 distinct values in any block;
- for `KECCAK`, slots 12 and 13 are at most 1 and `(slot 14, slot 15)` is in `{(0,0), (1,0), (1,1)}`; for every other op, slots 9 (or 7) and up are zero. So slots 12 to 15 hold at most one nonzero value;
- slots 4 to 11 are unconstrained for `KECCAK`, and constrained or zero otherwise; the bound treats them as free.

A block is 16,384 consecutive words of the stacked bytecode (`16 * 2^k` words, slot `s` at `[s * 2^k, (s+1) * 2^k)`), or the whole of a shorter one.

- For each block, `blockAt` sums the words of its slots that may be nonzero (slot 3 and up) into `m`, and the slots' distinct-value caps (0, 6, free, 1) into `d`. It charges `blockBound m (min m d) L`.
- `blockBound` is monotone in `m` and in `d` (every term is, `cap` and `np2` included; the loop term is monotone because of the `max ... 32832`). So the most nonzero and distinct words the classes allow give the class's maximum.
- `newBound k` adds one zero block's `starts` peak, and `Bytecode::new` adds the `blocks` vector (`outerBound`, 12,288 bytes at `k = 19`, live throughout).
- The IV preimage (`preimage`, `9 + 8 * 16 * 2^k` bytes, 67,108,880 at `k = 19`) is allocated on the fresh heap and freed before the blocks: it is a transient peak only (`preimage_le`).

### 3.3 The maximum

`totalBound k = outerBound k + newBound k + decodeBound k + verifyBound`:

- `decodeBound k = 24 * (2^24 - 6 - 16 * 2^k)` (24 bytes an input word, the review's case check);
- `verifyBound = 64 MiB` (section 4).

Evaluated by `decide +kernel`:

| `k` (bytecode `16 * 2^k` words) | `newBound` | `decodeBound` | `totalBound` |
| --- | --- | --- | --- |
| 16 | 144,942,448 | 377,487,216 | 589,540,064 |
| 17 | 289,753,808 | 352,321,392 | 709,187,136 |
| 18 | 579,376,528 | 301,989,744 | 948,481,280 |
| **19** | **1,158,621,968** | **201,326,448** | **1,427,069,568** |

- `total_max`: the maximum over `k ≤ 19` is at `k = 19`: **1,427,069,568 bytes, 96.66% of `H`**.
- `total_le_heap`: every valid input fits with **49,325,440 bytes** (47 MiB) to spare.

The two levers, if more room is ever needed: proving the `2S` loop form gives back 109 MB, and the verify allowance can come down from 64 MiB towards the audited 3 MB (section 4).

## 4. `verify_execution`'s allowance (review M3)

### 4.1 The target

- **Allowance: `verifyBound = 64 MiB` (67,108,864), deliberately loose.**
- **Audit** (H0, `runH0/verify/`): every allocation inside `verify_execution` is sized by the proof's announced shape. That shape is checked against constants before it sizes anything:
  - `log_memory ≤ 30`;
  - six table heights ≤ 30;
  - `stack_log ∈ [16, 30]`;
  - `log_inv_rate ∈ [1, 4]`;
  - the bytecode length.
- **No allocation scales with the stream or the openings.** The worst of 23,000 shapes sums to 2.54 MB of allocations; the arguable figure is 3 MB.
- **What 64 MiB buys:** room for every allowance whose derivation is loose but harmless to keep, so the fewest sites change.

### 4.2 Today's `wB` and what changes

`wB = 973,907,216` is `WalkB/Defs.lean`'s sum of per-part allowances. Each allowance is a callee budget evaluated at the largest shape the walk checks before the call. The proposed allowances sum to 63.91 MB:

| allowance (module) | today | value at today's shape | measured | proposed | change |
| --- | --- | --- | --- | --- | --- |
| `cS1`, `cS2`, `cS3`, `cS9` (`WalkB/Defs`) | 0.13 MB | | small | same | none |
| `cP45`: `build_layout` (`Layout/BuildLayoutBudB`) | 60,000,000 | `blBud 6` = 59,210,530 | 200,032 | 4,000,000 | `plB` and `hB` charge a full regrowth per push (quadratic in `nK = 158`); charge geometric growth (capacity at most `2 nK`, so at most `2 × 24 × 2 nK` for placements) |
| `cA`: `verify_gkr_grand_products` (`Bus/GkrB/Defs`) | 70,000,000 | `gk 63` = 60,311,593 | 52,352 | 4,000,000 | `bSe` charges two `scaledBudget`s (90,272 each) per 4-element `multilinear_eval`, which builds no `Scaled` table (`Scaler` builds one only at 256 uses or more): `bSe = 64 * 4 + 160`; then `gk 63` is below 1 MB. Keeping depth 63 (the check) avoids a new hypothesis |
| `cB`: bytecode share and forms (`Bytecode/EvaluateB`) | 90,000,000 | `evBudget` at `k = 34` | 429,296 | 4,000,000 | add the hypothesis `k ≤ 23` (`Bytecode::new` at fewer than `2^24` input words); charge 16 bytes an `E` (today 64) and `Scaled` tables only at 256 uses or more. At `k = 23` that is `16 * 2^14 + 16 * 2^9 + 7 * 22,528 + 160` ≈ 0.43 MB |
| `cS` × 3: one side of the side loop (`Layout/AddScaledBG`, `asB`) | 690,000,000 | `asB 81 5 2` and `asB 258 81 2` | about 60,000 each | 2,000,000 each | `asB` charges a full regrowth on every insert (quadratic); charge geometric growth of each `Form`'s monomial vector (at most twice the final size, 81 and 258 monomials) |
| `cS4`, `cS5`, `cS6`, `cS7` (`table_sumcheck`, the claims, `verify_keccak`, `ring_switch`) | 27,000,000 | | 0.86 MB together | same | none: loose (25 to 400 times), but they fit |
| `cS8`: `extend_desugared` (`Runtime/ExtendDesugaredB`) | 20,000,000 | `gSum` quadratic | 156,992 | 2,000,000 | `gSum` charges `240 i + 727` for every capacity `i < c`; charge geometric growth (`do_reserve_and_handle` doubles): at most `2 × 48 × c` bytes plus `osMax` per claim (`160 × 12,300`) |
| `cP66`: `verify_stacked_opening` | 16,777,216 | | 630,000 | same | none |

### 4.3 Scope of the re-derivation

- **Allowance functions that change** (6 modules): `BuildLayoutBudB` (`plB`, `hB`), `GkrB/Defs` (`bSe`), `EvaluateB` (`evBudget` and a `k ≤ 23` precondition), `AddScaledBG` and `AddScaledBudgetB` (`asB`, `insCharge`), `ExtendDesugaredB/Defs` (`gSum`).
- **Constants and joins that change:**
  - `BusBalB/Defs` (`cA`, `cB`, `cS`, `bbB_lt`), `WalkB/Defs` (`cP45`, `cS8`, `k_vals`, `wB_lt`, `wB_room`, `wB_heap`);
  - the 21 other `WalkB`/`WalkC` parts and `MainB/Budget`, `MainB/SFin`, `MainWR/Defs`, `MainWR/SFin`, which cite `k1`..`k9` and `wB` only through `omega` over the closed forms. In all, 28 files mention `wB` (`grep -rlw wB Rv64mc/Proof`).
- **The one new hypothesis**, `k ≤ 23` for `evaluate`, comes from `main`: the bytecode's length is a power of two times 16 within an input below `2^24` words, so `16 * 2^k ≤ 2^23`.
- **What carries over:**
  - The allowance arithmetic carries over unchanged in form. A budget proof today shows `NEXT` advances by at most the sum of the sizes allocated at the checked shapes; under llff the same sum bounds `hi`, by `Canon.alloc_hi` and `Canon.dealloc_hi`. Every allowance function stays a valid vtop allowance, and tightening one is pure arithmetic.
  - The machine proofs that discharge them do not carry over in any case. The faithful image changes the templates (S0: 8 of 230 survive), so every budget proof is redone in phase P against the new image. The tightened definitions above are what those proofs should target, at no extra cost.
  - The per-site arguments in the audit table (`runH0/verify/` and H0's report) are the derivations each new proof follows.

### 4.4 Decodability and the abort outcome

- `main` builds the stream with `(0..n).map(..).collect()`, which allocates `16n` bytes for the announced `n` before reading any scalar. On a non-decodable input (`n` near `2^26`, a short input) the allocation fails and the guest halts with `ABORT` from the allocator. That is the specified outcome for malformed input, not a violation.
- So the contracts allow `ABORT` from any allocation (section 5). The no-exhaustion claim is made only for decodable inputs: input lengths consistent with the counts, within `2^24` words.
- Under decodability the budget of section 3 holds, and `Canon.alloc_ok` turns it into "every allocation succeeds".

## 5. The contract shape (review M4)

`Rv64mc/Heap/Frame.lean` states the definitions. Two lemmas show the pieces compose: `HeapPost.hi_le` and `FrameH.trans`. `countingSortT_sortLoop` ties `counting_sort`'s exact transition to the loop lemma.

### 5.1 Ghost state

- A contract quantifies over the ghost hole list `h : LHeap` and the blocks in use `live : List Hole`, outside `HoldsT`.
- `AllocAt ae m h live` ties them to memory:
  - the static `ALLOCATOR` holds `bottom`, `top` and `used`;
  - `used` is the sum of the live sizes;
  - the hole headers are where `HolesAt` says, at the image's offsets of `Hole`'s two fields (Rust may reorder them; `AllocEnv` records the layout F2 reads off the image);
  - `Canon h.list live` holds.
- The hole list is a function of memory; `live` is not, which is why it is a parameter.
- `HolesAt` is used here and nowhere in the bound. F2 proves `HoleList::allocate_first_fit` and `deallocate` against it: their header writes take `HolesAt` of `h` to `HolesAt` of the model's result.

### 5.2 A function's contract

With `HoldsT` unchanged in form, a function `f` with peak `P_f` and drift `D_f` has the contract

```
∀ live own τ, HoldsT env p f need
  (fun regs m => Pre regs m ∧ HeapPre ae live own τ m)
  (fun regs m r' m' => Post regs m r' m' ∧ HeapPost ae live own τ D_f (Spec regs m r' m') m' ∧
     FrameH env live own (regs .x2) (Out regs m) m m')
  Out (HeapStop ae τ P_f)
```

- **`HeapPre`:** `AllocAt` with `live`, the owned blocks (`own`: the buffers of `&mut Vec` arguments, and values the call consumes and drops) among `live`, and the top at most `τ`.
- **`HeapPost`:**
  - The blocks in use on return are **exactly** `new ++ (live minus freed)`, up to permutation, with `freed ⊆ own`.
  - A growing `&mut Vec` puts its old buffer in `freed` and its new one in `new`, so "entry blocks unchanged" is no longer claimed.
  - Exactness means nothing leaks, which is what `HeapPost.hi_le` (top at most `τ + D_f`) needs.
  - `Spec freed new` is the function's own relation to its result, for example "the returned `Vec`'s buffer is the one block of `new`".
- **`FrameH`** replaces `Env.Frame`'s "everything below `NEXT` is kept, `NEXT` only grows" by per-block ownership.
  - A call keeps every word of every block live at entry that it does not own (`Prot live own`), besides its stack and `Out`.
  - Free bytes are no longer protected: headers move, and a callee may reuse a hole anywhere.
  - Composition (`FrameH.trans`) needs the callee's protected set to include the caller's: every block the caller keeps must be live and unowned at the callee's entry. The caller proves this from its own `HeapPost` bookkeeping.
- **`HeapStop`:** an `ABORT` (`a0 = 2`) only where `ae.top < τ + P_f + minSize`, as `BudgetStop` with `NEXT` replaced by the top bound.
  - At `main`, the decodable-input hypothesis and `Budget.total_le_heap` exclude it; non-decodable inputs may abort (section 4.4).
  - Inside, `Canon.alloc_ok` is the step that turns room into success.

### 5.3 Exact transitions below `group_by_word`

A `(P, D)` summary of `counting_sort` would lose the loop lemma: composed by vtop, eight summaries give `8 (2056 + S)`. So:

- **Exact contracts.** The allocator calls and the small runtime functions inside `counting_sort` state their heap post as the model's exact step: `__rust_alloc`, `__rust_alloc_zeroed`, `__rust_dealloc`, `__rust_realloc`, `RawVec` growth, `to_vec`, and the drops. Each is `HoleList.allocate`, `HoleList.deallocate`, or `grealloc`'s composition, with `ABORT` where `allocate` returns `none`.
- **`counting_sort`'s contract** is `countingSortT l keysBytes S 8`, exactly.
- **`group_by_word`'s proof** iterates it with the caller's drop. `countingSortT_sortLoop` identifies the result with `sortLoop`, and `sortLoop_hi` bounds it.
- **From `group_by_word` up**, contracts are the `(P, D)` summaries of 5.2:
  - `group_by_word`: the first three lines of `blockBound` (pairs, loop, grouping);
  - `block_members`: `blockBound m d L`;
  - `Bytecode::new`: `newBound`.

### 5.4 Relation to today's framework

| today (bump allocator) | heap framework |
| --- | --- |
| the word `NEXT` in memory, read by `Env.next` | the ghost `(h, live)` with `AllocAt`; the bound is `h.list.hi` |
| `Fits env B regs m`: `NEXT + B ≤ heapEnd` | `τ + P_f + minSize ≤ ae.top` with `HeapPre`'s `hi ≤ τ` |
| `BudgetStop` | `HeapStop` |
| `Env.Frame`: `NEXT` grows, every word outside the stack, `[NEXT, NEXT')`, `NEXT` and `Out` kept | `FrameH`: the protected blocks' words kept; `HeapPost` gives the exact live set |
| `Env.MayWrite`'s `[NEXT before, NEXT after)` | the free bytes at entry, the owned blocks, the new blocks, the allocator's statics and headers |
| allowance arithmetic (`NEXT` advances by at most the sum allocated) | unchanged: `Canon.alloc_hi` and `Canon.dealloc_hi` make every sum allowance a bound on `hi` |

- **What changes in `Core`:**
  - `Env` loses `nextAddr` and gains an `AllocEnv`.
  - `Holds.post`'s frame becomes `FrameH` with the ghost `live`/`own`.
  - `Windows` keeps its stack and code clauses.
  - Its heap clause ("objects below `NEXT`") becomes "objects in `live`" (`Placed` and `VecT` gain the block they live in).
- **What stays:** `HoldsT`'s statement form, `Frame.trans`'s shape (now `FrameH.trans`), and the `Stop` mechanism.

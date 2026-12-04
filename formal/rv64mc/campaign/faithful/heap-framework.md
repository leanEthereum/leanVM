# The heap framework (batches F1, F1b)

Branch `formal/rv64mc-heap-h0`. This document is design: statements and the written argument the proofs will follow. What is machine-checked is named by its Lean declaration; everything else is argued here and becomes a proof obligation of the pilot (`campaign/briefs/taskP0.md`) or of the phase after it. `H = 0x78000000 - 0x20000000 = 1,476,395,008` bytes. Inputs are fewer than `2^24` words, and the claim is no heap exhaustion on **decodable** inputs (section 4.4).

## 1. What is proved (all under `Rv64mc/Heap/`, axioms at most `propext`, `Classical.choice`, `Quot.sound`)

| module | content |
| --- | --- |
| `Llff.lean` | linked_list_allocator 0.10.6 transcribed: `splitHole` (`split_current`), `firstFit`, `HoleList.allocate`, `deallocate` with `insertWalk`, `mergeNext`, `checkMergeTop/Bottom`, `LHeap` (`Heap` with `used`), the guest's `galloc`, `gdealloc`, `grealloc`, and `HolesAt` (the headers in memory) |
| `Canon.lean` | the canonical form `Canon l live` (holes are exactly the heap minus the blocks in use, sorted with strict gaps, 8-aligned, at least 16 bytes): `canon_init` (and `canon_init_guest` at the guest's heap), `allocate_canon` (any power-of-two alignment), `deallocate_canon` (a block in use is freed without panic), `deallocate_free`, `firstFit_spec` |
| `Bound.lean` | the top `HoleList.hi` is the least bound of the blocks in use (`Canon.hi_le`, `Canon.stop_le_hi`); the vtop rules `Canon.alloc_hi` (an allocation of `s` raises it by at most `s`) and `Canon.dealloc_hi` (a free never raises it); `Canon.alloc_le_suits`, `Canon.region_in_hole`, `Canon.freed_suits`; `Canon.alloc_ok` (no failure while `hi + s + 16 ≤ end`); `copyLoop_hi` |
| `SortLoop.lean` | `Canon.alloc_free`, `Canon.alloc_le_region`; `sortLoop_hi` (`τ + 3S + 2072`, any number of passes, `S ≥ 2056`, any input copy); `sortLoop_vtop` (`τ + k (2056 + S)`, any `S`); `sortLoop_some` (no pass fails with `τ + 4S + 4200` of room) |
| `Budget.lean` | the parametric block bound, its maximum over the block classes, and the room (section 3) |
| `Frame.lean` | the contract shape (section 5): `GhostOk`, `AllocAt` and `AllocAt.unique`; `PostRel` with `PostRel.trans`, `PostRel.hi_le`, `ghost_alloc`, `ghost_dealloc`; `HeapPre`, `HeapPost`, `HeapPost.hi_le`, `HeapPost.trans`; `MayWriteH`, `FrameH`, `FrameH.trans`, `FrameH.keeps`; `Room`, `HeapStop`; `countingSortT`, `countingSortT_sortLoop` |

## 2. The loops (review M1)

- **The copy loop.** `copyLoop_hi` covers "allocate a copy of `S`, free the old one", repeated `k` times, with an input block whose size suits `S` (`suits x.size S`: equal, or at least `S + 16`). It is the shape of the first pass's input, the `Filter` collect's `16 * cap` buffer: `cap` is a power of two at least `m`, so `16 * cap` is `S` or at least `S + 16`. The top stays at most `τ + S`.
- **The sort loop.** `group_by_word`'s eight passes are `sortLoop S 2056 align 8 l x`. Each pass allocates `starts` (2056 bytes), then the copy (`S = 16m`), frees `starts`, then frees the old copy, in the order `crates/verifier/src/bytecode.rs` makes them.
  - For `S ≥ 2056` (at least 129 pairs) and any input block: `sortLoop_hi` gives a top of at most `τ + 3S + 2072` after every allocation, and the final copy ends there.
  - For every `S`: `sortLoop_vtop` gives `τ + k (2056 + S)`, at most `8 * 4104 = 32,832` for the eight passes when `S < 2056`.
  - The bound the budget charges is `max (3S + 2072) 32832` for `m ≥ 1`.
  - **Room is not the bound.** `sortLoop_hi` and `sortLoop_vtop` are about runs whose operations succeeded. `sortLoop_some` proves that with `τ + 4S + 4200` bytes of heap they all do: before `starts` the top is at most `τ + 3S + 2072`; before the copy at most 2056 more; the frees never panic. So the room the loop asks is `S + 2128` above its bound. Section 3.3 charges it once.
- **Open: the `2S` form.** `τ + 2056 + 2S` is the measured worst case: hill climbing by H0 and by the review, and an exhaustive scaled search with 3.9M states. It would save 262,144 bytes on each of 416 blocks (109 MB). It is not proved: the proof needs to know which hole `starts` spoils, and holes of `S + 8` bytes defeat a simple invariant. The `3S` form fits (section 3), so `2S` is not on the critical path.

## 3. `Bytecode::new`'s bound over every valid bytecode (review M2)

### 3.1 One block, parametric

`block_members(block)` of a block of `L` words, `m` of them nonzero, `d` distinct, allocates in this order:

1. `group_by_word`'s `Filter` collect of `(u64, u16)` pairs: capacities 4, 8, ..., `cap(m) = max 4 (np2 m)`, 16 bytes each, each growth a new buffer (the default `realloc`).
2. The eight sort passes.
3. The grouping loop: per new value, `vec![position]` (2 bytes, 16 rounded), then possibly `members`' growth (32-byte elements, capacities 4, ..., `cap(d)`).
4. Per repeated position, the position vector's growth: capacities 1, 4, 8, 16, ... (16-byte minimum blocks); with `c` positions it allocates `f(c)` bytes in all: 16 for `c = 1`, 32 for `c = 2..4`, 48 for `c = 5..8`, and `2^(k+2) + 16` for `c` in `(2^(k-1), 2^k]`, `k ≥ 4`. Since `f(c) ≤ min(16c, 8c + 24)` (checked to `c = 70,000` by the review), the total over the values is at most `min(16m, 8m + 24d)`.
5. Then `pairs` is dropped.
6. `block_members`: `order` (`8d`), the second `counting_sort`'s `starts` (`8 (L + 2)`), its `sorted` (`8d`), the drop of that `starts`, and the result (`32d`).
7. Then the drops of `sorted` (into the result's iterator), `order` and `members`.

Charged by the vtop rules (`Canon.alloc_hi`, `Canon.dealloc_hi`), with the sort loop charged by section 2:

```
blockBound m d L = 0                                                       if m = 0
                 = (32 cap(m) - 64) + max (48m + 2072) 32832 + (64 cap(d) - 128)
                   + min (16m) (8m + 24d) + 2 alignSize (8d) + 8 (L + 2) + 32d   otherwise
```

This bounds the top above the call's entry top during the call, and the end of every block the call leaves live. A block with no nonzero word allocates and frees only `starts` buffers, eight of 2056 bytes and one of `8 (L + 2)`: drift `0` (`Canon.hi_le`), peak `max 2056 (8 (L + 2))` (`zeroPeak`; no valid bytecode has a zero block shorter than 255 words, but the pilot's theorem quantifies over every block).

- **Checked against the native traces** (`runH0/sim`, mode `param`, `m` and `d` read off each block's trace; `runH0/paramall.sh`, output `runH0/paramall.out`). The 34 inputs are the 11 adversarial R0 inputs, the 9 production fixtures, 13 generated profiles and `junk:complete-k8-19`.
  - **One-sided:** every block of every input has peak and drift within `blockBound`.
  - **Two-sided** (review N5): per block, the sum of the sizes allocated outside the sort loop is at most the formula's non-loop terms, and the difference is between 0 and 100,296 bytes over all blocks of all inputs. The difference is the position-vector term's slack (`min (16m) (8m + 24d)` against the real growth, at most 262,144); every other term matches the allocations exactly. No term is missing.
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
- `newBound k` adds one zero block's peak, and `Bytecode::new` adds the `blocks` vector (`outerBound`, 12,288 bytes at `k = 19`, live throughout).
- The IV preimage (`preimage`, `9 + 8 * 16 * 2^k` bytes, 67,108,880 at `k = 19`) is allocated on the fresh heap and freed before the blocks. It is below the blocks' bound at every `k` (`preimage_le`: `preimage k ≤ outerBound k + newBound k`), so it is not `Bytecode::new`'s peak. That it is one exact allocation rests on `Chain<Copied, FlatMap<_, [u8; 8], _>>` being `TrustedLen` in the pinned nightly; were it not, the collect would grow by doubling, still below 2^28 bytes on the fresh heap.
- **Not yet linked:** `slotDMax` is read off the validity predicate by hand (this section), not proved from `validEncodingRust` on the Model. `blockBound` is not yet proved of `block_members`' model trace. Both are the pilot's deliverable 3 (`taskP0.md`). `Budget.lean`'s theorems are arithmetic: the bound's maximum, and that it fits.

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
- `total_le_heap`: the bound's maximum fits with 49,325,440 bytes to spare.
- **Room** (`roomBound k = totalBound k + 16 L + 2144 + minSize`). Room is needed once, above the last block's entry top: the sort loop's `S + 2128` above its bound (`sortLoop_some`, `16m ≤ 16L`), and `Canon.alloc_ok`'s header. `room_le_heap`: `roomBound 19 = 1,427,333,872`, and every `k` fits with **49,061,136 bytes** (46.8 MiB) to spare. This is the margin.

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
| `cP45`: `build_layout` (`Layout/BuildLayoutBudB`) | 60,000,000 | `blBud 6` = 59,210,530 | 200,032 | `2^22 = 4,194,304` (`buildLayoutP`, `Shared/Contracts/Layout.lean`, the frozen contract's constant, which E0 sums) | `plB` and `hB` charge a full regrowth per push (quadratic in `nK = 158`); charge geometric growth (capacity at most `2 nK`, so at most `2 × 24 × 2 nK` for placements) |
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
  - The allowance arithmetic carries over in form. A budget proof today shows `NEXT` advances by at most the sum of the sizes allocated at the checked shapes; under llff the same sum bounds `hi`, by `Canon.alloc_hi` and `Canon.dealloc_hi`, **provided each size is charged as `alignSize`** (at least 16, a multiple of 8). The bump allocator charges the raw size (`guest-legacy/src/main.rs`), so an allowance that counts an allocation under 16 bytes at its raw size undercounts by up to 15 bytes each under llff. Every re-derived formula must use `alignSize`: for example `bSe = alignSize (64 * 4) + 160`.
  - The machine proofs that discharge them do not carry over in any case. The faithful image changes the templates (S0: 8 of 230 survive), so every budget proof is redone in phase P against the new image. The tightened definitions above are what those proofs should target, at no extra cost.
  - The per-site arguments in the audit table (`runH0/verify/` and H0's report) are the derivations each new proof follows.

### 4.4 Decodability and the abort outcome

- `main` builds the stream with `(0..n).map(..).collect()`, which allocates `16n` bytes for the announced `n` before reading any scalar. On a non-decodable input (`n` near `2^26`, a short input) the allocation fails and the guest halts with `ABORT` from the allocator. That is the specified outcome for malformed input, not a violation.
- So the contracts allow `ABORT` from any allocation (section 5). The no-exhaustion claim is made only for decodable inputs: input lengths consistent with the counts, within `2^24` words.
- Under decodability the room of section 3 holds, and `Canon.alloc_ok` turns it into "every allocation succeeds".
- A `with_capacity` or growth beyond `isize::MAX` bytes does not reach the allocator: `RawVec` panics (`capacity_overflow`), and the guest halts with `ABORT` from its panic handler. With `P` computed in `Nat` from the announced counts, that case also has no `Room`, so `HeapStop` (section 5.3) covers it. The `RawVec` contracts (pilot deliverable 2) state it.


## 5. The contract shape (reviews M4, R1-1 to R1-3)

`Rv64mc/Heap/Frame.lean` states every definition below and proves the composition lemmas on the model. The rest of this section is the design of the `Core` change. It is a design only: no `Core` module is modified yet; the pilot implements it in new modules (`taskP0.md` deliverable 0).

### 5.1 Ghost state

- **The ghost and `GhostOk`.** A contract quantifies, outside `HoldsT`, over the ghost allocator `h : LHeap` and the blocks in use `live : List Hole`. `GhostOk ae h live` is the model half:
  - the heap's ends are `ae.bottom` and `ae.top`;
  - `Canon h.list live` holds;
  - `h.used` is the sum of the live sizes.
- **`AllocAt ae m h live`** adds memory. The static `ALLOCATOR` holds:
  - `first.size = 0`;
  - `pending_extend = 0` (its low byte);
  - `bottom`, `top`, `used`;
  - the hole headers, where `HolesAt` says, at the image's offsets of `Hole`'s two fields (`AllocEnv.sizeOff`, `nextOff`: Rust may reorder them).
- `first.size` and `pending_extend` are pinned because 0.10.6 reads them only in `extend`, which the guest never calls. The pins make that a stated fact rather than a reading.
- **Memory determines the ghost allocator** (`AllocAt.unique`, given `0 < ae.bottom`), so the exact contracts below can name the `h` they act on. `live` is not in memory, which is why it is a parameter.
- **`AllocEnv.Ok env ae`:**
  - `0 < bottom ≤ top`;
  - the static lies outside the heap, below `stackLimit`, and outside `env.Static`'s range `[staticLo, staticHi)`.

  These are what let `FrameH` keep the caller's stack and the static data.
- **`HolesAt` and F2.** F2 proves the image's `allocate_first_fit` and `deallocate` against `HolesAt`: their header writes take `HolesAt` of `h` to `HolesAt` of the model's result.

### 5.2 The live set

- **`PostRel live own τ D live'`:** every block in use at entry that the call does not own survives (`b ∈ live`, `b ∉ own` gives `b ∈ live'`), and every block of `live'` not in `live` ends at most `τ + D`.
- **It is canonical.** It names no `freed` or `new` list: a block freed and allocated again at the same place is in both `live` and `live'`, and nothing depends on whether it was "freed then new". `spec` is a predicate of `live'`, for example "the returned buffer is in `live'`", so it is stable under this too.
- **The top** (`PostRel.hi_le`): with `GhostOk` before and after, `hi ≤ τ` at entry gives `hi ≤ τ + D` on return.
- **Composition** (`PostRel.trans`, and `HeapPost.trans` with memory):
  - The second call is entered at `τ + D₁`, with the first's live set.
  - Its owned blocks must be in use and either the caller's own or new since the caller's entry (`b ∈ own ∨ b ∉ live`).
  - The composite is a `PostRel` at `D₁ + D₂`.
  - Transients (new in the first, freed by the second) need no mention: they are in neither `live` nor `live₂`.
  - `freed ⊆ own` is re-established by the side condition: an unowned block of the caller's is unowned in both calls.
- **One-step instances on the model:**
  - `ghost_alloc`: `LHeap.alloc` keeps `GhostOk` with the new block in use; its effect is `PostRel` at `D = alignSize size`.
  - `ghost_dealloc`: freeing an owned block never panics, keeps `GhostOk` without it, and is `PostRel` at `D = 0`.
  - `realloc` (`grealloc`) is the two composed by `PostRel.trans` at `D = alignSize newSize`, the old block owned.

### 5.3 How `Holds`, `HoldsT` and `Windows` change

Today:

- `Holds.pre env need Pre ret top regs m` = `Entry ∧ stackLimit + need ≤ top ∧ env.Static m ∧ NEXT ≤ heapEnd ∧ Pre ∧ top % 16 = 0`.
- `Holds.post env Post Out ret top regs m r' m'` = `AbiRegs ∧ env.Frame top (Out regs m) m m' ∧ env.Static m' ∧ Post`.
- `HoldsT.pre` adds `Windows env top m`.
- `Env.Frame` is "`NEXT` grows within the heap, every word outside `MayWrite` (the stack below `top`, `[NEXT, NEXT')`, `NEXT`'s word, `Out`) kept".

The change, field by field:

| piece | today | heap framework |
| --- | --- | --- |
| `Env` | `nextAddr`, `heapEnd`, `layout : heapEnd ≤ staticLo ≤ staticHi ≤ nextAddr ∧ nextAddr + 8 ≤ stackLimit` | `nextAddr` removed; `alloc : AllocEnv` added with `AllocEnv.Ok env alloc`; `heapEnd` is `alloc.top`; `layout : heapEnd ≤ staticLo ≤ staticHi ≤ stackLimit` |
| `Holds.pre` | the conjunct `(env.next m).toNat ≤ env.heapEnd.toNat` | removed; the contract's `Pre` carries `HeapPre ae live own τ m` (and `Room ae τ P` in a no-abort contract) |
| `Holds.post` | the conjunct `env.Frame top (Out regs m) m m'` | `FrameW (W regs m) m m'`: every word outside a write set `W` kept. The contract supplies `W := MayWriteH env ae live own top (Out regs m)`, closing over its ghost `live`, `own`. `Holds` gains `W` as a parameter in place of `Out`'s role in the frame (`Out` stays as the contract's extra writes) |
| `HoldsT.pre` | `Holds.pre ∧ Windows` | unchanged in form |
| `Windows.nextAddr_ge`, `Windows.nextAddr_aligned`, `Windows.next_ge` | `NEXT`'s address in the stack window and aligned; `NEXT ≥ 0x10000000` | removed; replaced by `alloc_in_window` (the allocator's static in a window, 8-aligned, for its loads and stores) and `heap_ge : 0x10000000 ≤ alloc.bottom` |
| `Windows.heapEnd_le` | `heapEnd ≤ 0x78000000` | kept, as `alloc.top ≤ 0x78000000` |
| `Windows.top_le`, `data_ok`, `code_within` | | unchanged |
| `Fits env B regs m`, `BudgetStop` (`Core/HoldsB.lean`) | `NEXT + B ≤ heapEnd`; abort only without it | `Room ae τ P`, `HeapStop ae τ P` |

Lemmas that change:

- `Holds.call`: its hypothesis `hnext` goes.
- `Env.Frame.refl`, `Env.Frame.setMem_stack`, `Env.static_setMem_stack`: restated for `FrameW`, without `NEXT`.
- `Env.Frame.getMem_above`: the caller's stack at or above `top` is kept; it follows from `FrameH.keeps`.
- `Env.Frame.getMem_below_next` (heap below `NEXT` kept): replaced by "words of protected blocks are kept", which is `FrameH` itself.
- `Env.Frame.trans`: becomes `FrameH.trans`.
- `Windows.heap` (an access in `[NEXT, heapEnd)` is in a window): becomes "an access in `[alloc.bottom, alloc.top)`".
- `Windows.nextAddr`: becomes `Windows.alloc`.
- `Env.lowerHeap` and the `HoldsT.within` budget lemmas (`Core/HoldsB.lean`): dropped, not restated. With `τ` and `D` explicit in `HeapPost`, a contract states its bound itself, so the `lowerHeap` device that derived `NEXT`'s bound from a family of contracts is not needed (review F1, R2-3).

What stays: the `Stop` mechanism and the windows lemmas `callee`, `stack`, `stackObj`, `heapObj`, `data`, `dataSub` and `noCodeAt`. `Holds` gains the write-set parameter `W`, so `HoldsT`'s signature changes: every combinator over it (`call`, `mono_need`, `mono_stop`, and `mono_post` for the write set) is re-proved over `W`, not reused (R2-3).

**As built (pilot P0, deliverable 0).** New modules, today's `Core` untouched: `CoreH/Env.lean` (`EnvH`, `AllocEnv.Fields`, the image's `AllocEnv.image`), `CoreH/Holds.lean` (`FrameW`, `StackW`, `HoldsH`, `HoldsH.call`, `FrameW.refl`, `FrameW.setMem_stack`, `FrameW.trans`), `CoreH/HoldsT.lean` (`WindowsH`, `HoldsTH`, `HoldsTH.call`, `mono_need`, `mono_stop`, `mono_post`, `WindowsH.heap`, `WindowsH.alloc`), `CoreH/Contract.lean` (`HeapW`, `ContractH`, `ContractTH`), `CoreH/Tactic.lean` (`rv_frameW`, `rv_staticH`, `rv_windowsH`: what `rv_symT`'s closer does for `Env.Frame`, `Env.Static` and `Windows` by name), `Heap/Ghost.lean` (R2-1, R2-5). `AllocEnv.Ok` takes `stackLimit`, `staticLo`, `staticHi` (R2-2), and `MayWriteH`, `FrameH` take `stackLimit`, so `Heap/Frame.lean` no longer imports today's `Env`. `WindowsH` has `alloc_ge` and `heap_ge` for `NEXT`'s three fields; the static's alignment and its fields' offsets are `AllocEnv.Fields`, an `EnvH` field, so `WindowsH` holds only what depends on the windows.

### 5.4 A function's contract

With the changed `Holds` of 5.3, a function `f` with peak `P_f` and drift `D_f` has two contracts. The no-abort one:

```
∀ live own τ, HoldsT env p f need
  (fun regs m => Pre regs m ∧ HeapPre ae live own τ m ∧ Room ae τ P_f)
  (fun regs m r' m' => Post regs m r' m' ∧ HeapPost ae live own τ D_f (Spec regs m r' m') m')
  (W := fun regs m => MayWriteH env ae live own (regs .x2) (Out regs m))
```

The total one replaces `Room` in the precondition by `Stop := HeapStop ae τ P_f`. Sort-loop regions (`Bytecode::new` and what it inlines) get only the no-abort contract (review F1, R2-4): the total one's unconditional `D_f` needs room that a run without `Room` lacks, and it is not needed, because `main` enters `Bytecode::new` on the fresh heap with fewer than `2^24` words, where `Room` holds whether or not the rest of the input decodes.

- **Room is distinct from the bound.**
  - `P_f` is what `Canon.alloc_ok` needs at every allocation inside.
  - `D_f` bounds the blocks left live.
  - For `block_members`, `P = blockBound m d L + 16m + 2144` (`sortLoop_some`'s room above the loop's bound) and `D = blockBound m d L`.
  - The budget charges `P - D` once (section 3.3, `roomBound`).
- **The frame** (`FrameH`) keeps every word outside `MayWriteH`, that is outside:
  - the call's own stack below the entry `sp`;
  - `Out`;
  - the allocator's static;
  - the heap's words that are not in protected blocks (`Prot live own`: in use at entry and not owned).

  Outside the heap this is today's `Env.Frame` (`FrameH.keeps`: the caller's stack, the static data, the input region at `0x10000000`). Inside the heap, free bytes and hole headers are not protected: a callee may reuse a hole anywhere.
- **Composition at a call.**
  - The caller instantiates the callee's `live` with its current ghost live set and the callee's `own` with the blocks it hands over.
  - `FrameH.trans` needs the callee to protect what the caller protects. Every block the caller keeps is live and unowned at the callee's entry, which `HeapPost.trans`'s side condition gives.
  - `HeapPost.trans` composes the live sets.
  - A `&mut Vec` that grows is owned by the callee. Its old buffer leaves `live'`, its new buffer is in `live'` and ends at most `τ + D`, and the caller's `spec` names the new one.
- **Abort.**
  - `HeapStop`: `a0 = 2` only without `Room`.
  - At `main` the statement's stop is the disjunction of `HeapStop` (with `P` a `Nat` function of the announced counts) and the input-exhaustion stop. It links to `BoolVerdict`'s `v = 2 ∧ decodeInput words = none`.
  - On a decodable input of fewer than `2^24` words, `room_le_heap` excludes `HeapStop`.

### 5.5 Exact transitions below `group_by_word`

A `(P, D)` summary of `counting_sort` would lose the loop lemma: composed by vtop, eight summaries give `8 (2056 + S)`. So:

- **Exact contracts.** The allocator calls and the small runtime functions inside `counting_sort` state their heap post as the model's exact step on the `h` that `AllocAt.unique` names: `__rust_alloc`, `__rust_alloc_zeroed`, `__rust_dealloc`, `__rust_realloc`/`finish_grow`, `RawVec` growth, `to_vec`, and the drops. Each is `HoleList.allocate`, `HoleList.deallocate`, or `grealloc`'s composition, with `ABORT` where `allocate` returns `none`.
- **`counting_sort`** is `countingSortT l keysBytes S 8`, exactly.
- **`group_by_word`** iterates it with the caller's drop. `countingSortT_sortLoop` identifies the result with `sortLoop`; `sortLoop_hi` bounds it and `sortLoop_some` gives progress under room.
- **From `group_by_word` up**, contracts are the `(P, D)` summaries of 5.4:
  - `group_by_word`: the first three lines of `blockBound` (pairs, loop, grouping);
  - `block_members`: `blockBound m d L`, room `+ 16m + 2144`;
  - `Bytecode::new`: `newBound`.

### 5.6 Relation to today's framework, in one table

| today (bump allocator) | heap framework |
| --- | --- |
| the word `NEXT` (`Env.nextAddr`, `Env.next`) | the ghost `(h, live)` with `AllocAt`; the bound is `h.list.hi` |
| `Holds.pre`'s `NEXT ≤ heapEnd` | removed (`HeapPre` in `Pre`) |
| `Fits env B`: `NEXT + B ≤ heapEnd` | `Room ae τ P`: `τ + P + minSize ≤ alloc.top`, `HeapPre`'s `hi ≤ τ` |
| `BudgetStop` | `HeapStop` |
| `Holds.post`'s `Env.Frame`: `NEXT` grows, every word outside the stack, `[NEXT, NEXT')`, `NEXT` and `Out` kept | `FrameW` with `W = MayWriteH`: every word outside the stack, `Out`, the allocator's static and the unprotected heap kept (`FrameH`); `HeapPost` gives the live set |
| `Env.Frame.trans` | `FrameH.trans` (frames) and `HeapPost.trans` (live sets) |
| `Windows`' three `NEXT` fields | `alloc_in_window`, `heap_ge` |
| allowance arithmetic (`NEXT` advances by at most the sum allocated) | the same sums bound `hi` (`Canon.alloc_hi`, `Canon.dealloc_hi`), with sizes charged as `alignSize` |

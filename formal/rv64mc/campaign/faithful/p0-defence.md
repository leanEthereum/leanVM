# Defence: pilot P0 (the heap framework on the faithful image's machine code)

- **Worktree / branch:** `leanVM-t11`, `formal/rv64mc-faithful`.
- **Base:** `fed3d90d3` (the heap framework merged into the faithful image's branch).
- **Head:** the commit that adds this file and `pilot-costs.md`, on top of `a4db85c8e`.
- **Brief:** `campaign/briefs/taskP0.md`, including its R2 section.
- **Commits, oldest first:**
  - `0e07ebe89` D0: the framework in `Core`'s shape.
  - `78904bb63` D5: `main`'s decoding statement.
  - `c403b7237` D2: the allocator contracts.
  - `5f684f3d1` D3: the model composition and classes.
  - `bca8e67b5`, `7ba06a6b7`, `a4db85c8e` D4: `Bytecode::new`, partial.
  - `caaefcd34`, `d74c60a51`, `fa4712bb6` D6: `drop_glue`.
  - `3564c2d88`, `646969647`, `bd707293c` D7a: `ring_switch`, partial.
  - `a734712ed`, `750b99054` D7b: `verify_stacked_opening`, two regions.
  - `2ad9aea62` D1: `allocate_first_fit`, plus the `deallocate` counterexample and its correction.
  - `cd1319c0e`: docs.
- **Measurements:** in `pilot-costs.md`.

The lead wrote D0 and the module-level fix-ups. Sub-agents wrote D1 to D7 from precise briefs. The lead rebuilt, linted and committed each piece; the sub-agents did not commit.

## Decisions

### P0-1. The framework in new modules (`Rv64mc/CoreH/`, `Rv64mc/Heap/Ghost.lean`)

**What.**
- `EnvH`: today's `Env` without `nextAddr`, with:
  - `alloc : AllocEnv`;
  - `alloc_ok : AllocEnv.Ok stackLimit staticLo staticHi alloc` (R2-2);
  - `alloc_fields : AllocEnv.Fields alloc` (the field offsets are aligned words inside the static);
  - `layout : alloc.top ≤ staticLo ≤ staticHi ≤ stackLimit`.
- `FrameW W m m'`: every word outside `W` is kept.
- `HoldsH` / `HoldsTH`: `Holds` / `HoldsT` with:
  - the precondition minus `NEXT ≤ heapEnd`;
  - the postcondition's `Env.Frame` replaced by `FrameW (W regs m)`;
  - `W` a parameter.
- `WindowsH`: `alloc_ge` and `heap_ge` in place of `NEXT`'s three fields.
- Re-proved over `W` (R2-3): `HoldsH.call`, `HoldsTH.call`, `mono_need`, `mono_stop`, and the new `mono_post`.
- The 5.4 shapes: `HeapW` (which is `MayWriteH`), `ContractH` (with `Room`), `ContractTH` (with `HeapStop`).
- `CoreH/Tactic.lean`: `rv_frameW`, `rv_staticH`, `rv_windowsH`, `memNat_setMem_eq/_ne`.
- `AllocEnv.image`: the static `ALLOCATOR` at `0xa0002008`, 48 bytes:
  - `used` at 0;
  - `HoleList` at 8, with `first.size` 8, `first.next` 16, `bottom` 24, `top` 32, `pending_extend` 40;
  - `Hole`: `size` at 0, `next` at 8.
- `Heap/Frame.lean`'s `AllocEnv.Ok`, `MayWriteH` and `FrameH` take words instead of today's `Env`, so the module no longer imports `Core.HoldsB`.
- `Heap/Ghost.lean` (R2-1, R2-5): `PostRel.fresh`, `refl`, `mono`, `of_subset`, `ghost_alloc_fresh`, `ghost_realloc`, `dealloc_raw`, `ghost_dealloc_raw`.

**Why.**
- The brief requires new modules; today's proofs depend on `Core`.
- `W` is a parameter rather than built in: a heap contract closes over its ghost `live`/`own` (5.3).
- The executor (`rv_symT`) is generic in the contract but knows `Env.Frame`, `Env.Static` and `Windows` by name. Editing `Tactic/` would rebuild everything (the W8 rules forbid it), so the missing support is macros in a new file. Its cost shows in every machine proof (P0-9).
- Rejected: keeping today's `Env` with a ghost `NEXT` word to reuse the executor's closers. It contradicts 5.3, and no such word exists in the image.

**Claims.**
- No existing statement or proof changed: `git diff fed3d90d3 --stat -- formal/rv64mc/Rv64mc/Core formal/rv64mc/Rv64mc/Tactic formal/rv64mc/Rv64mc/Proof` is empty.
- `Heap/Frame.lean`'s diff only generalizes three signatures and adds a Mathlib import; no proof changed.
- The `AllocEnv.image` offsets are the image's. `-Zprint-type-sizes` on `guest/` reports `Heap { used, holes }` (48), `HoleList { first: 16, bottom, top, pending_extend }` (40) and `Hole { size, next }` (16). The lift uses `ALLOCATOR + 8` as `self` in `__rust_alloc`.
- D1's proof confirms the offsets independently: the code reads only `[self+8]`, `[cur]`, `[cur+8]`.

**Evidence.**
- `lake build Rv64mc Rv64mcFaithful` gives `Build completed successfully (10728 jobs)`, rc 0, at the head.
- `CARGO_ENCODED_RUSTFLAGS=-Zprint-type-sizes cargo build --release --locked` in `guest/` gives rc 0, output in `scratchpad/runP0/tl/pts.txt`, lines 11767 to 11778 and 12033 to 12035.

### P0-2. `allocate_first_fit` total at the image (D1)

**What.**
- `AffSpecT` (`Alloc/AllocateFirstFitDefs.lean`) for every ghost hole list `hs`:
  - **Pre:** `HolesAt (memNat m) 0 8 (self+8) hs` and `HolesOk` (what `Canon` gives); `self`'s two words inside the static; the result's 24 bytes on the caller's stack; `align ∣ 8`; `size + align ≤ 2^63`.
  - **Post:** a `match` on `firstFit hs (alignSize size) align`. Either `Ok(p, align, S)` with `HolesAt` of the result, or `Err` (align word 0) with `hs` unchanged.
  - **Write set:** the result, `self+8`, and the holes' bytes.
- Proved: `AllocateFirstFit.total` (over any `p` with the template) and `total_image`.

**Claims.** The code reads nothing `AllocAt` does not pin.
- The front-padding branch is dead for 8-aligned holes and `align ∣ 8`.
- The layout check fails only where `firstFit` is `none` anyway.

**Evidence.** Both theorems are pinned at `[propext, Classical.choice, Quot.sound]`. The heaviest declaration, `splitT`, uses 185k heartbeats; its limit is 280k.

**Call sites.**
- `__rust_alloc`: `self = ALLOCATOR + 8`; the result at `sp + 8` of its own frame, at or above the callee's `sp`.
- The inlined allocations in `Bytecode::new` (labels 403, 446, 542, 610) and in `ring_switch`: the same arguments.
- D4's `head_ok` and `copy_ok` and D7a's `alloc0` discharge `AffPre` from `AllocAt` with `env.alloc = AllocEnv.image`.

### P0-3. Finding: the first `deallocate` contract was false, and the model is not exact at one point

**What.**
- `Hyps.DeallocSpecT` is refuted by `DeallocateCex.deallocSpecT_false`: a concrete run, evaluated by the kernel, on an environment with `alloc = AllocEnv.image`.
- In linked_list_allocator 0.10.6, `Cursor::try_insert_back` merges a node at `bottom + 8` down to `bottom` (`check_merge_bottom`, in an inner block that shadows `node`) and returns the unmerged cursor. The image does the same.
- `HoleList.deallocate` merges from the merged node instead.
- Corrected contract: `DeallocSpecTC`, whose precondition `DeallocPreC` adds `ptr = bottom ∨ bottom + 16 ≤ ptr`. `deallocPreC_of_allocAt` proves it at every free of a block in use, via `Canon.addr_ne`.
- Every user was switched:
  - D4's frees discharge the conjunct from `Canon`.
  - D6's `total` and `total_image` take `DeallocSpecTC`.
  - D7a's local `DeallocH` was false for a second reason as well (its `keep` could contain the freed block). It is now proved from `DeallocSpecTC` (`deallocH_of_specTC`).
  - D7b's local contract asks `AllocAt` with `b ∈ live`, which `Canon` keeps away from `bottom + 8`, so it was sound as written.
- `Llff.lean`'s docstring now states the exception; `Hyps.DeallocSpecT`'s docstring says it is refuted.

**Why it matters.** Until the switch, D4's frees and D6's `total` took a false hypothesis, so they were vacuous. This is the pilot's most important finding about trust.
- Every hypothesis `Prop` that phase P takes must be refuted or proved early.
- The F2 allocator proofs should come before the large proofs that assume them.

**Evidence.** `grep -rn 'Hyps.DeallocSpecT\|deallocPre_of_allocAt' Rv64mcFaithful --include=*.lean` matches only `Hyps.lean`, `DeallocateDefs.lean` and `DeallocateCex.lean`.

### P0-4. The allocator contracts (D2)

**What** (`Alloc/Hyps.lean`, all `def … : Prop`).
- `DeallocSpecT` (superseded, P0-3), `RustAllocSpecT`, `FinishGrowSpecT`, `GrowSpecT` (one statement for the eight `grow_one` templates, which differ only in `(align, size)`), `GrowOneSpecT`, `DoReserveSpecT`.
- Each is the exact model step on the ghost `h` (`galloc`, `grealloc`, `growStep`), with `ABORT` exactly where the model returns `none`, or on `GrowOvf` (capacity overflow, computed in `Nat`).
- Proved:
  - `allocAt_iff`;
  - `dealloc_allocAt` and `deallocPre_of_allocAt`: the drop-site bridge;
  - `galloc_some`, `growStep_post`, `growStep_some`, `not_room_of_ovf`;
  - `RustAllocSpecT.contractTH`, `GrowSpecT.summary` and `FinishGrowSpecT.summary`: `HeapPost` at the aligned size, with provenance (R2-1) and `HeapStop`;
  - `HoldsTH.of_forall`.

**Call sites read.**
- `__rust_alloc` in `Bytecode::new` at pcs 261, 306 and 348.
- `deallocate` at pcs 287 and 569, and from `finish_grow`.
- `do_reserve` at pc 382: the header at `sp+0xb0`.
- `grow_one` at pc 555 (the header on the stack) and pc 560 (the header inside a heap buffer, hence `HdrOk`'s second disjunct).

**Not proved.** All of them except `allocate_first_fit`. They are F2's to prove.

### P0-5. The composition theorem on the model (D3)

**What.**
- The trace language and its vtop theorem (`run_spec`).
- `membersOps` and `blockMembersT`: 3.1's order, with the departures documented.
- The amortized bounds `posOps_cost` and `groupOps_cost`.
- `membersOps_spec` and `blockMembersT_spec` (m ≥ 1), from `Canon`, `l.hi ≤ τ` and the room `τ + blockBound + 16m + 2144 + minSize`:
  - the trace succeeds;
  - peak and top at most `τ + blockBound`;
  - entry blocks kept;
  - new blocks end below that bound;
  - `Canon` holds on return.
- `membersOps_zero` (m = 0): peak `τ + zeroPeak L`, drift 0.
- `blockBound_mono` and `blockBound_le_blockAt` from `validEncodingRust`.
- `newT_spec`: `Bytecode::new`'s model trace peaks at most `τ + outerBound k + newBound k` over every valid bytecode.

**Deviation from the brief.** The `m = 0` room is `τ + zeroPeak L + minSize`, not `τ + 2160`, since the second `starts` needs `8 (L + 2) + 16`. `roomBound` already covers it.

**Not covered.** The IV preimage in `newT` (`preimage_le` covers it by arithmetic).

### P0-6. `Bytecode::new` on the machine (D4), partial

**Proved** (`BytecodeNew/`).
- The `Filter` collect: `collect_ok`, with `__rust_alloc` exact on `galloc` and `do_reserve` exact on `growStep`.
- One `counting_sort` pass: `pass_ok`, ending in exactly `countingSortT h.list 2056 (16m) 8` followed by the caller's `deallocate`, with the copy holding `countingSortRust`.
- The eight passes: `sort_ok`, ending exactly in `sortLoop`'s result, stopping only where `sortLoop` fails.
- No abort under `Room`: `sort_room`.
- The pairs' free: `pfree_ok`.
- `GhostOk.used_lt`.

**Not proved.**
- The grouping loop.
- `block_members`' region.
- The loop over blocks and the IV.
- The entry, and so the composition into the whole function.

**Map correction.** The first pass enters at label 398, not 394. Its input block is the collect's buffer, of `alignSize (16 cap)` bytes.

### P0-7. `main`'s decoding: the statement (D5)

**What.**
- `MainDecodeSpecT`: a `HoldsTH` from `main`'s entry, `Stop` = `HeapStop` (fresh heap, `decodeP`) ∨ `InputStop`.
- `decodeP`: in `Nat`, from the decoded counts.
- Proved:
  - `exhausted_or_leftOver_iff` (the input stop iff `decodeInput = none`);
  - `room_decodeP` and `room_new` (through `room_le_heap`);
  - `not_heapStop`, `not_inputStop`;
  - `MainDecodeSpecT.stopB`: `MainSpecB`'s stop shape.

**Not proved.** The contract itself. Inputs between `2^24` and `2^25` words are outside its quantifier.

### P0-8. `drop_glue::<Vec<Vec<Form>>>` total at the image (D6)

**What.** `DropSpecT`, for all `live own τ`:
- **Pre:** the four nesting levels' buffers distinct, in `live` and owned (`vvB`); an empty vector owns nothing.
- **Post:** `HeapPost` at `D = 0` with `live' = live.diff (vvB …)`, and no owned block remains (R2-5).
- **Write set:** `HeapW`.
- **Stop:** none; `deallocate`'s panics are ruled out by ownership.

Proved: `total` and `total_image`, from `env.alloc = AllocEnv.image` and `DeallocSpecTC` only.

**Call sites.**
- `DropGlueLayout` s0/s1.
- `BuildLayout` s48/s49: the header inside a heap buffer.
- `Walk` s18/s64: the header on the stack.
- `Walk` s55 was not traced.

### P0-9. `ring_switch` and `verify_stacked_opening` (D7a, D7b): parts, for measurement

**`ring_switch`.**
- `RsSpec`: `HeapPost` at `rsD = 1280`; the transcript is abstract (`Tr`, `TrLocal`).
- Proved parts: `entry`, `err`, `alloc0`, `dup0`, and `coef0` (a 116-instruction chunk of the squaring kernel).

**`verify_stacked_opening`.**
- The drop region (`drop_full_ok`, 161 instructions, 12 frees).
- The `evaluate_basis` loop (`eval_ok`).

**Callee contracts.** All local, as hypothesis `Prop`s.

**Finding (S0's M3, tier choice).**
- One executor run's cost grows much faster than its length: 116 instructions take 4 s, about 510 take 118 s, about 625 take 535 s.
- With parts of 100 to 150 instructions, a 2,000-instruction function costs about as much per instruction as a small one.
- So tier A stays affordable, with a projection in `pilot-costs.md`.

## What the framework needed that the design missed

1. `deallocate`'s model is inexact at `bottom + 8`, and the first contract was false (P0-3).
2. `ContractH`'s `Pre` cannot name `live`/`own`, so a contract that consumes a block its arguments name cannot be stated in it.
   - Every agent wrote `∀ live own τ, HoldsTH …` by hand.
   - Also missing: a standard shape for a callee that allocates, frees what it allocates and may abort (`live ⊆ live'`).
3. Nobody calls `__rust_dealloc`: the image inlines `GlobalAlloc::alloc`/`dealloc` everywhere.
   - The `used` update is in the caller's code, and the allocator primitives are `HoleList::allocate_first_fit`/`deallocate`.
   - So every function with a free needs the memory half of `AllocAt` (`AllocMem`) and a step lemma (`alloc_step`, `dealloc_step`, `allocAt_keep`, `allocAt_keep'`).
   - These were written four times; one shared module should come first in phase P.
4. `used < 2^62` from `GhostOk` (`GhostOk.used_lt`) is needed for the inlined `used +=` store.
5. Executor support for the new names. `rv_symT` does not close:
   - windows from `WindowsH` or the allocator's fields;
   - `noCodeAt`, or a callee's `WindowsH`;
   - `HoldsTH.post` (not split as `HoldsT.post` is).

   Also, `rv_staticH`'s `assumption` and `rv_windowsH`'s `simp [*]` hit whnf timeouts or recursion on long store chains.

   Agents worked around each in their own files. A `Tactic/` change, with one full rebuild, is owed before phase P.

## Not done

- **D4:** `group_by_word`'s grouping loop, `block_members`' region, the loop over blocks and the IV, the entry, and the whole-function theorem at `newBound`.
- **D7:** `ring_switch`'s other parts (17 kernel chunks, the `p` loop) and `total`; `verify_stacked_opening`'s other regions.
- **D1:** `deallocate`'s walk loop, entry and main theorem. `backT` elaborates, but the kernel rejects it with deep recursion; the draft is in `scratchpad/aff/BackT_draft.lean`.
- **Unproved hypotheses:** every callee contract taken as a hypothesis `Prop` is unproved. That covers D2's set, `MemsetH`, `MemcpyH`, `HaltH`, and D7's `GrindH`, `DuplexH`, `EvalSpecT`, `MulSpecT`. Each is a statement only; none is checked against its template except D2's (by reading) and `deallocate`'s (by the counterexample). Each must be proved or refuted (P0-3's lesson).
- **Tooling and duplication:**
  - `type-layouts.sh` is not adapted to `guest/` (`-Zprint-type-sizes` was run by hand);
  - the shared heap-step lemmas are duplicated across `BytecodeNew/Heap.lean`, `RingSwitch/{Help,AllocStep}.lean`, `Drop/DropGlueVecVecForm.lean` and `StackedOpening/Eval.lean`;
  - the Model's private counting-sort lemmas are copied into `Heap/BlockMembers/Radix.lean` and `Heap/Classes.lean`.
- **Ledger:** no `notes/total-status.md` or `README.md` rows were added, since the faithful image has no ledger yet.

## Where to look hardest

1. **Vacuity of the remaining hypothesis `Prop`s** (P0-3 happened once). In particular:
   - `GrowSpecT`'s `HdrOk`;
   - `FinishGrowSpecT`'s exclusions `0 < a5`, `0 < a3`;
   - D7's local contracts with `True` posts;
   - `MemsetH` and `MemcpyH`'s frames.
2. **`sort_ok`'s claim of an exact heap** against `countingSortT_sortLoop`, and `sort_room`'s `sortPeak` for `S < 2056`.
3. **`DropSpecT`'s `HdrAt`.** It allows the header inside a live block outside `vvB`; check `BuildLayout`'s s48/s49.
4. **`DeallocPreC`.** It is the only exclusion added to the allocator contract. Check that `Canon.addr_ne` is what makes it hold at every free.
5. **The cost figures.** Three agents' self-reported times were wrong by a factor of 5 to 7; `pilot-costs.md` uses the harness's durations.

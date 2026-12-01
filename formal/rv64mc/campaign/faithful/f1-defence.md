# Defence: batches F1 and F1b (the heap framework's design)

## Header

- **Base:** `a462f3cd3` (H1's `sortLoop_hi`), on `06dea064e` (`formal/rv64mc-safety`).
- **Head:** the commit that adds this file.
- **Commits, F1:**
  - `75ef9c215` (M1);
  - `e83dbb9f8` (M2);
  - `1dcbdbb56` (M3);
  - `2df3ad5a1` (M4);
  - `87f2baa0a` (nits);
  - `a3471c805` (P0 brief).
- **Commits, F1b:**
  - `67440963f` (R1-2);
  - `6bd7db844` (R1-1, R1-3; it also carries the document's nits N1, N2, N5, N6, N7);
  - `1fba6c1a6` (R1-4);
  - this one (N9).
- **Files:**
  - Lean: `Rv64mc/Heap/{Llff,Canon,Bound,SortLoop,Budget,Frame}.lean`, all new since `06dea064e`;
  - campaign: `campaign/faithful/{heap-framework,review-h0,review-f1,h0-defence,f1-defence,inventory}.md`, `campaign/briefs/taskP0.md`;
  - no existing tracked file changed (`git diff --stat 06dea064e HEAD`: 12 files, all additions);
  - the argument is `heap-framework.md`; this file records decisions and evidence.

## Decisions

### D1. The loops' input block and room (M1, R1-2)

- **What.**
  - `sortLoop_hi` (`SortLoop.lean`) takes any input block.
  - `copyLoop_hi` (`Bound.lean`) takes `suits x.size S`.
  - `sortLoop_vtop` covers every `S`.
  - `sortLoop_some` proves that with `τ + 4S + 4200` bytes no pass fails.
- **Why.**
  - The first pass's input is the `Filter` collect's `16 * cap` buffer, and it ends below `τ`. That is all the window invariant needs, so no size hypothesis is needed for the sort loop.
  - For progress, the alternative was to charge `P_block = blockBound + 16m + 2144` with plain `alloc_ok`. I proved the progress lemma instead and charge that room in the budget (D2), so both hold.
- **Claims.**
  - `sortLoop_some`'s room is `τ + 4S + 4200`. Before `starts` the top is at most `max τ x.stop ≤ τ + 3S + 2072`, so `starts` needs `τ + 3S + 4144`. Before the copy the top is at most 2056 above that, so the copy needs `τ + 4S + 4144`. Both frees succeed by `deallocate_canon`.
  - No statement of H0 or H1 was weakened. Hypotheses were only dropped or relaxed: `firstFit_spec` lost `hmin`, `copyLoop_hi` relaxed `x.size = S` to `suits x.size S`, `sortLoop_hi` lost `hx`.
- **Evidence.**
  - `lake build Rv64mc.Heap.Frame Rv64mc.Heap.Budget` gives `Build completed successfully (4359 jobs)`, rc 0.
  - `#guard_msgs` pins: `sortLoop_some`, `sortLoop_vtop` and `sortLoop_hi` depend on `[propext, Classical.choice, Quot.sound]`.
- **Not done.** The `2S` form (`τ + 2056 + 2S`), measured by H0's and the review's searches, is not proved (`heap-framework.md` section 2).

### D2. The parametric bound, its maximum, and the room (M2, R1-2, N1, N3, N4, N5)

- **What.** `Budget.lean`:
  - the bounds: `blockBound`, `zeroPeak`, `blockAt`, `newBound`, `totalBound`, `roomBound`;
  - the theorems: `total_max`, `total_le_heap`, `room_le_heap`, `preimage_le`, `blockBound_free`, `blockBound_few`.
- **Why.**
  - The position vectors are charged `min (16m) (8m + 24d)` rather than `16m`, which left 28 MB.
  - The loop term `max (3S + 2072) 32832` makes the bound monotone, so one evaluation per block class suffices.
  - Room is charged once (`16L + 2144 + minSize`), at the last block, rather than per block.
- **Claims.**
  - `totalBound 19 = 1,427,069,568` is the maximum over `k < 20`.
  - `roomBound 19 = 1,427,333,872`, which leaves **49,061,136** bytes of `H`.
  - `preimage k ≤ outerBound k + newBound k` for every `k < 20`.
  - The theorems are arithmetic. `slotDMax` is not yet linked to `validEncodingRust`, nor `blockBound` to the model trace; both are P0's deliverable 3.
- **Evidence.**
  - `decide +kernel` for each theorem; pins: "does not depend on any axioms" (6 pins).
  - `runH0/paramall.sh`, output `runH0/paramall.out`: 34 lines, all "within E(m,d,L)".
  - Two-sided: the non-loop formula minus the real allocations lies in `[0, 100,296]` over all blocks, with the position-vector term at most 262,144.
  - The review's independent `budget.py` reproduces `total_max`.
- **Not done.** The link to the Model's validity predicate and to the trace (P0).

### D3. `verify_execution` at 64 MiB (M3, N6, N7)

- **What.** `heap-framework.md` section 4.
- **Why.** A deliberately loose figure with the fewest changed modules, as the coordinator asked. The audit's 2.5 MB supports it with a twentyfold margin.
- **Claims.**
  - Today's allowance functions evaluate, at the walk's shapes, to: `blBud 6` = 59,210,530; `gk 63` = 60,311,593; `gk 36` = 30,979,171; `vkB 27 12` = 20,888,844; `gSum 400` = 19,442,800.
  - The proposed allowances sum to 63.91 MB.
  - Re-derived formulas must charge `alignSize`.
- **Evidence.** `lake env lean` on a probe importing `Proof/Layout/BuildLayoutBudB`, `Proof/Bus/GkrB/Defs`, `Proof/Keccak/VerifyKeccakB/Defs` and `Proof/Runtime/ExtendDesugaredB/Defs` prints `(59210530, 60311593, 30979171, 20888844, 19442800)`.
- **Not done.** The re-derivation itself (phase P).

### D4. The contract shape (M4, R1-1, R1-3, N8)

- **What.** `Frame.lean`:
  - definitions: `AllocEnv`, `AllocEnv.Ok`, `GhostOk`, `AllocAt`, `PostRel`, `HeapPre`, `HeapPost`, `MayWriteH`, `FrameH`, `Room`, `HeapStop`, `countingSortT`;
  - proved: `AllocAt.unique`, `PostRel.trans`, `PostRel.hi_le`, `ghost_alloc`, `ghost_dealloc`, `HeapPost.hi_le`, `HeapPost.trans`, `FrameH.trans`, `FrameH.keeps`, `countingSortT_sortLoop`.
- **Why.**
  - The frame keeps everything outside an explicit write set, so outside the heap it is `Env.Frame`. This answers R1-1: F1's `FrameH` kept only heap blocks.
  - The live-set relation names no `freed`/`new` witnesses, so it is canonical and `spec` is stable under free-then-reallocate (R1-3).
  - The rejected alternative was F1's `HeapPost` with `freed`/`new` lists, which would need `HeapPost.trans` to reconcile witnesses.
- **Claims.**
  - `PostRel.trans` needs only that the second call's owned blocks are the caller's own or new since its entry; transients cancel without mention.
  - `ghost_dealloc` gives the free's `PostRel` at `D = 0` and rules out `deallocate`'s panics.
  - `FrameH.keeps` gives today's guarantee for the caller's stack, the static data and the input region.
  - Section 5.3 names every field and lemma of `Holds`, `HoldsT`, `Windows` and `HoldsB` that changes.
- **Evidence.** 10 `#guard_msgs` pins in `Frame.lean`. Eight depend on `[propext, Quot.sound]`, and `ghost_alloc` and `ghost_dealloc` on `[propext, Classical.choice, Quot.sound]`, as printed by `#print axioms`.
- **Not done.** The `Core` change itself (P0 deliverable 0), and F2.

## Which caller uses which conjunct

There are no machine call sites yet. On the model, the composition lemmas consume the conjuncts below; the pilot's call sites must do the same.

| conjunct of `HeapPost` (callee's return) | used by |
| --- | --- |
| `AllocAt ae m' h' live'` | the next call's `HeapPre` (via `HeapPost.trans`); `AllocAt.unique` to name `h'` for an exact contract |
| `PostRel`'s first half (unowned survive) | `PostRel.trans` (the caller's unowned survive both calls); the caller's `Prot` for `FrameH.trans` |
| `PostRel`'s second half (new end at most `τ + D`) | `PostRel.hi_le`, giving the next call's `hi ≤ τ + D` |
| `spec live'` | the caller's functional post (for example, the returned buffer is in `live'`) |

| conjunct of `HeapPre` / `Room` (callee's entry) | discharged by |
| --- | --- |
| `AllocAt ae m h live` | the caller's own `HeapPre` at entry, or the previous callee's `HeapPost` |
| `∀ b ∈ own, b ∈ live` | the caller's ghost bookkeeping (`HeapPost.trans`'s `hown₂`) |
| `h.list.hi ≤ τ` | `PostRel.hi_le` after the previous step, at `τ := τ_caller + Σ D` |
| `Room ae τ P` | the caller's `Room` with `τ_callee + P_callee ≤ τ_caller + P_caller`; at `main`, `Budget.room_le_heap` under decodability |

## Not done, overall

- the `2S` loop form;
- `blockMembersT` and its composition theorem, and the classes from `validEncodingRust` (P0 deliverable 3);
- the `Core` adaptation (P0 deliverable 0);
- F2 (the allocator's machine code, of which P0 proves `allocate_first_fit`);
- the 64 MiB re-derivation (phase P).

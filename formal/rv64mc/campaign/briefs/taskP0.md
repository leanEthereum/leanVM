# Faithful image, batch P0: the heap framework's pilot on machine code

Prove, on the faithful image's machine code, the functions that decide whether the heap framework (`campaign/faithful/heap-framework.md`, branch `formal/rv64mc-heap-h0`) works at the scale of phase P. Measure what each proof costs, so the phase can be sized on data.

## Where

- **Worktree:** `/home/devops/leanEthereum/leanVM-t11`, branch `formal/rv64mc-faithful`.
- **Image:** `guest/`'s faithful image (sha256 `8174ecc2...`, `imageF.sha256`), lifted to `Rv64mc/GenF/`.
- **Inventory:** `campaign/faithful/inventory.md` on that branch; the rows this batch needs are copied below.
- **Bring over first:** `formal/rv64mc/Rv64mc/Heap/` from `formal/rv64mc-heap-h0` (commits `7d0950803` to the F1b head). Use a `git checkout formal/rv64mc-heap-h0 -- formal/rv64mc/Rv64mc/Heap formal/rv64mc/campaign/faithful/heap-framework.md`, committed as its own commit. The modules are pure and import only `Rv64mc.Core.HoldsB` and Mathlib.
- **Defence:** `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runP0/DEFENCE.md`.

## Read first

- `heap-framework.md` sections 2, 3 and 5: the loops, the parametric block bound and the room, the contract shape and how `Holds`, `HoldsT` and `Windows` change.
- `Rv64mc/Heap/Frame.lean`: `GhostOk`, `AllocAt`, `AllocAt.unique`, `PostRel` and its lemmas, `HeapPre`, `HeapPost`, `HeapPost.trans`, `MayWriteH`, `FrameH`, `FrameH.trans`, `Room`, `HeapStop`, `countingSortT`, `countingSortT_sortLoop`.
- `Rv64mc/Heap/SortLoop.lean` (`sortLoop_hi`, `sortLoop_vtop`, `sortLoop_some`) and `Rv64mc/Heap/Budget.lean` (`blockBound`, `roomBound`).
- `campaign/faithful/review-h0.md` (majors M1 to M4) and `campaign/faithful/review-f1.md` (R1-1 to R1-4).
- `crates/verifier/src/bytecode.rs`: `Bytecode::new`, `block_members`, `group_by_word`, `counting_sort`.

## The functions, from the inventory

`counting_sort`, `group_by_word` and `block_members` have no function of their own in the faithful image: they are inlined into `Bytecode::new`, as is `is_valid_encoding_of_a_leanisa_program` (the inventory's "no faithful counterpart" list). Their contracts become cut-point statements inside `Bytecode::new`'s template, not function contracts.

| module (`Rv64mc.GenF.`) | instructions | back-edges | callees | function |
| --- | --- | --- | --- | --- |
| `Verifier.Bytecode.Bytecode.New` | 951 | 25 | 12 | `Bytecode::new` (with the four inlined functions) |
| `Core.Ptr.DropGlueVecVecForm` | 122 | 6 | 1 | `drop_glue::<Vec<Vec<Form>>>` (nested frees) |
| `Verifier.RingSwitch.RingSwitch` | 2,481 | 8 | 10 | `ring_switch` (over 2,000; the fewest back-edges of the four) |
| `LinkedListAllocator.Hole.HoleList.AllocateFirstFit` | 79 | 4 | 0 | the allocator (F2) |
| `LinkedListAllocator.Hole.HoleList.Deallocate` | 166 | 6 | 3 | the allocator (F2) |
| `Rustc.RustAlloc` | 24 | 0 | 2 | `__rust_alloc` |
| `Alloc.RawVec.RawVecInner.FinishGrow` | 97 | 0 | 4 | `finish_grow` (the default `realloc` path) |
| `Alloc.RawVec.RawVecU16.GrowOne` and the other `GrowOne`s | 31 each | 0 | 2 | `RawVec::grow_one` |
| `Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal` | 38 | 0 | 2 | `do_reserve_and_handle` |

The other functions over 2,000 instructions:

| function | instructions | back-edges |
| --- | --- | --- |
| `verify_bus_balance` | 3,601 | 38 |
| `layout::tables` | 2,823 | 37 |
| `verify_stacked_opening` | 2,127 | 29 |

Regenerate the call graph with `python3 -I campaign/scripts/callgraph.py . OUT.json GenF` to get `Bytecode::new`'s 12 callees and their call sites.

## Deliverables, in order

0. **The framework in `Core`'s shape, in new modules** (`heap-framework.md` 5.3, which names every field and lemma that changes; do not modify today's `Core`, today's proofs depend on it):
   - the `Env` variant without `nextAddr`, with an `AllocEnv` and `AllocEnv.Ok`;
   - `Holds.pre` without `NEXT ≤ heapEnd`;
   - `Holds.post` with `FrameW` over a write set `W` in place of `Env.Frame`;
   - `Windows` with `alloc_in_window` and `heap_ge` in place of the three `NEXT` fields;
   - `Holds.call`, `FrameW.refl`, `FrameW.setMem_stack` and `Windows.heap`/`Windows.alloc` re-proved.

   Use the model lemmas of F1b as they stand: `HeapPost.trans` and `FrameH.trans` at every call, `ghost_alloc` and `ghost_dealloc` at every allocator call, `PostRel.hi_le` for the top. Contracts take the form of 5.4: `Room` in the no-abort contract's precondition, `HeapStop` as the total contract's `Stop`. If any of these does not fit a machine proof, change it on the model first and say why.

   Record the image's `AllocEnv`: the static `ALLOCATOR`'s address and size, the offsets of `HoleList`'s and `Hole`'s fields. Read them from the lift and `type-layouts.sh` (owed to F1 by G0's inventory: adapt it to `guest/`).
1. **`allocate_first_fit` on the machine** (`LinkedListAllocator.Hole.HoleList.AllocateFirstFit`, 79 instructions, a leaf), against `AllocAt`/`HolesAt`.
   - Its post is `HoleList.allocate` on the `h` that `AllocAt.unique` names, with `HolesAt` of the result and the statics updated.
   - This is the pilot's test of `AllocAt`: offsets, `used`, and whether the code reads anything `AllocAt` does not pin.
   - `deallocate` (166 instructions) is F2's; if time allows, start it.
2. **Allocator hypotheses** for what is not proved in 1, in one module, as named `Prop`s:
   - `deallocate`, `__rust_alloc`, the dealloc and realloc paths (`finish_grow`), `grow_one` and `do_reserve_and_handle`;
   - each post is `HoleList.allocate`/`deallocate`/`grealloc`'s result;
   - `ABORT` exactly where `allocate` returns `none`;
   - for `RawVec`, also the `capacity_overflow` panic beyond `isize::MAX` (an `ABORT` that `HeapStop` covers with `P` in `Nat`, `heap-framework.md` 4.4).

   They are F2's to prove. The pilot uses them as explicit hypotheses of its theorems, never as axioms.
3. **The composition theorem on the model.**
   - Define `blockMembersT`, `block_members`' allocation trace on the model as a function of the block's words, in the order of `heap-framework.md` 3.1.
   - Prove: from any `Canon` state with top at most `τ` and room `τ + blockBound m d L + 16m + 2144 + minSize ≤ top`, the trace succeeds (`sortLoop_some`, `Canon.alloc_ok`). Its top stays at most `τ + blockBound m d L`, during the call and on return. The result is a `PostRel` at `D = blockBound m d L` (`PostRel.trans` over the steps; the caller's blocks unowned).
   - For `m = 0` the peak is `zeroPeak L = max 2056 (8 (L + 2))` and the drift `0`.
   - Use `copyLoop_hi`, `sortLoop_hi`, `sortLoop_vtop`, `Canon.alloc_hi`, `Canon.dealloc_hi`, and two amortized lemmas: a position vector of `c` positions allocates at most `min (16c) (8c + 24)` bytes, and `members` at most `64 cap(d) - 128`.
   - Then prove `slotDMax`'s classes from the Model's `validEncodingRust` (`Model/Bytecode.lean`). With that, `Budget.newBound` bounds `Bytecode::new`'s model trace over every valid bytecode, which `Budget.lean` today only computes.
4. **`Bytecode::new` on the machine** (total, no abort under `Room`, budget), in this order:
   - the `counting_sort` region, with the exact post `countingSortT`;
   - `group_by_word`'s region, iterating it with the caller's drop (`countingSortT_sortLoop`), then the grouping loop;
   - `block_members`' region, with post `HeapPost` at `D = blockBound m d L` and room `+ 16m + 2144`;
   - the loop over blocks and the IV preimage, with post `HeapPost` at `newBound`.

   The functional half reuses the Model's `Bytecode::new` where the current `Spec/` has it.
5. **`main`'s decoding: the statement only.** State `main`'s decoding contract with `Stop` the disjunction of `HeapStop` and the input-exhaustion stop.
   - `P` is a `Nat` function of the announced counts: the stream's `(0..n).map(..).collect()` allocates `16n` bytes before reading.
   - State its link to `BoolVerdict`'s `v = 2 ∧ decodeInput words = none`: on a decodable input of fewer than `2^24` words, `Budget.room_le_heap` excludes `HeapStop`.
   - Prove it only if time allows; the statement fixes the `Stop` shape for phase P.
6. **One `drop_glue`:** `drop_glue::<Vec<Vec<Form>>>`, with post `HeapPost` (`PostRel` at `D = 0`, every inner buffer and the outer one owned) and `FrameH`. It must rule out `deallocate`'s panics from ownership (`ghost_dealloc`).
7. **Large functions:**
   - `ring_switch` (2,481 instructions, 8 back-edges): its full `HoldsT` contract with its heap post (about 2.5 KB of allocations, a constant `D`).
   - Beside it, time-boxed, one loop-heavy region of `verify_stacked_opening` (2,127 instructions, 29 back-edges). `verify_bus_balance` (38) and `layout::tables` (37) are the alternatives.
   - `ring_switch` alone would leave the cost per back-edge resting on `Bytecode::new`; this gives the projection a second point.
   - If either does not close in its time box, prove as many parts as you can and report the measured cost per part (S0's review M3: the choice between tiers A and C).

## Measure and report

- For each function or region:
  - lines of Lean;
  - build time and peak memory of its modules;
  - wall-clock spent;
  - which framework lemma or definition was missing or awkward.
- What changed in `heap-framework.md`'s shapes, if anything had to.
- The projected cost of phase P from these data points, per instruction and per back-edge, against the inventory's totals: 45,007 instructions and 587 back-edges.

## Rules

- **Lean:**
  - new modules only (`Rv64mc/Heap/` for model lemmas, a new directory such as `Rv64mc/ProofF/` for machine proofs);
  - no `sorry`, `axiom` or `native_decide`;
  - `#guard_msgs in #print axioms` on each main theorem.
- **Builds:**
  - every build and probe under `timeout` (3600 s for a build), rc checked, never piped into something that hides it;
  - only the modules you change, and one full build at the end;
  - keep a build at most 28 GB;
  - before the first build, rsync `/home/devops/leanEthereum/leanVM/formal/rv64mc/.lake/build/` in if this worktree's build is stale.
- **Commits:**
  - one per finished deliverable (amend fix-ups);
  - ending with `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`;
  - if git lacks an identity, `-c user.name=scaraven -c user.email=sc4raven@gmail.com`;
  - never change config; never push.
- **Housekeeping:**
  - wait on PIDs, never `pgrep -f`; leave nothing running;
  - no em or en dashes; Lean lines at most 120 characters.

## Added by the coordinator from review F1 round 2 (`campaign/faithful/review-f1.md`), part of deliverable 0

- **R2-1, provenance**: every contract that returns or regrows a buffer states in its `spec` that the buffer is fresh or recycled (`b' ∉ live ∨ b' ∈ own`), so `HeapPost.trans`'s side condition is dischargeable after a callee returns a buffer. Prove first, on the model: `ghost_alloc` exporting `⟨p, alignSize size⟩ ∉ live`, `PostRel.fresh`, `grealloc` as a stated `PostRel`, `PostRel.refl`, `PostRel.mono`.
- **R2-2**: restate `AllocEnv.Ok` over `stackLimit`, `staticLo`, `staticHi`, so that `Env` can carry it as a field.
- **R2-3**: section 5.3 must say the `HoldsT` combinators are re-proved over `Holds`' new write-set parameter `W`, not reused; drop the `lowerHeap`/`within` device.
- **R2-4**: sort-loop regions (`Bytecode::new`) get only the `Room` contract (no `HeapStop` total contract): `main` enters `Bytecode::new` on the fresh heap, where `Room` holds; say so in section 5.4.
- **R2-5**: `sortLoop_some`'s entry wrapper from `Canon` and `l.hi ≤ τ`; progress for `S < 2056` by `alloc_ok`; `ghost_dealloc` bridged from the raw layout size to the aligned one; the drop-glue `spec` states that owned blocks are gone (`PostRel` at `D = 0` does not).

# Defence: batch H0 (a provable heap bound for llff)

Worktree `leanVM-t7`, branch `formal/rv64mc-heap-h0`: commits `7d0950803` (model and canonical form) and `c6dcbd696` (bound lemmas). Scratch work is in `runH0/`: `nat/` (harness with traces), `sim/` (independent llff model and checks), `out/` (per-input results), `runall.sh`/`runall.out`, `verify/` (the verify audit), `lean/`. Nothing is left running.

## 1. Model and invariant (proved)

- `Rv64mc/Heap/Llff.lean` transcribes 0.10.6 function by function: `split_current` (front padding at `alignUp(addr+16, align)`, back padding refused when it cannot hold a 16-byte header), `allocate_first_fit`, `deallocate` (`try_insert_back`, `try_insert_after` with both `assert!`s as `none`, `try_merge_next_n(1|2)`, `check_merge_top/bottom`), `Heap` with `used`, and the guest wrapper (default `realloc` = alloc, copy, free). Headers in memory are `HolesAt`, with `Hole`'s field offsets left as parameters because Rust may reorder them. Left out: `extend` and `pending_extend` (never called), and overflow of the rounding (sizes far below 2^63).
- `Canon` (`Canon.lean`): holes sorted with strict gaps, holes and live blocks 8-aligned, sizes multiples of 8 and at least 16, pairwise disjoint, covering the heap. It is proved to be established by `init` and kept by allocation at any power-of-two alignment. It is also kept by `deallocate` of a live block, which never panics, and the `check_merge_*` calls are no-ops there. `firstFit_spec`: for alignment at most 8 the block is the front of the first hole with size `= s` or `≥ s + 16`, so a hole of `s + 8` does not suit.
- The Lean model was not cross-run against the trace. The Rust model in `sim/src/llff.rs`, which encodes the same rules, reproduces the real crate's address for every allocation, on 8.4M events of `keccak-19` and on all 39 inputs.

## 2. The argument

Candidates evaluated:

| candidate | result |
| --- | --- |
| per-block reset (after a block, one hole above the kept blocks) | **false**: about 5 to 10 holes remain after blocks of `keccak-19`, some of them below the kept result |
| live bytes plus a fragmentation term (Φ bounded at block boundaries) | true in the data (Φ ≤ 1.1 MB) but no proof route: preservation needs the hole count bounded from arbitrary states |
| exact per-call drift summed (review: 550 MB) | not sound by itself (first fit is not monotone); hill-climbing over adversarial entry states never beat the fresh drift (1,835,016 on all-distinct blocks), but that is evidence only |
| **vtop rules plus a two-slot lemma for the sort loop (bound E)** | **chosen** |

The vtop rules are proved from any canonical state: an allocation of `s` raises the top by at most `s`, a free never raises it, and the top is the least bound of the live blocks. Because they hold from any state, they are compositional and need no knowledge of the holes below the entry top. That handles the non-monotonicity counterexample: nothing is credited that the entry state could take away.

Bound E applies vtop to every event except the eight `counting_sort` passes of `group_by_word`. For those, the loop lemma says the top stays at most `τ + 2056 + 2S`, where `τ` is the top at the loop's entry and `S = 16m`. The passes alternate between two slots.

- **Pure copy loop.** Without `starts`, the pattern is "allocate a copy of `S`, free the old one", and its bound `τ + S` is proved in Lean (`copyLoop_hi`). The freed block's hole suits `S`, so the next copy lands no higher than it.
- **Real loop.** The 2056-byte `starts` can spoil that hole (the 8-byte rule), so one extra `S` can occur once. Adversarial search found exactly `2S + 2056`, for S from 2080 to 256K, with 8 and 24 passes, and no creep.
- **Proof sketch.** The `starts` positions never rise (the previous one's hole suits 2056). A pass whose copy goes above everything is followed by one with two suitable holes, of which `starts` can spoil at most one. The top then falls back.
- **Status.** NOT proved in Lean.

Checks on every event of all 39 inputs (11 R0, 9 production, 16 generated, and the review's combined ones such as `junk:complete-k8-19`) all hold:

- C1, vtop alloc and first fit at the first suitable hole;
- C2, the free rule, and the freed hole suiting its size;
- C3, a 16-byte block lands above 24-byte holes only;
- C4, the canonical form;
- C5, the loop bound;
- C6, drift and peak at most E's.

## 3. Numbers (H = 1,476,395,008)

- **`Bytecode::new`, bound E** (worst bytecode, 2^19 KECCAK instructions):
  - total: 32 blocks per slot × (8 free slots × 3,278,680 + 5 low slots × 1,247,400) = **1,038,926,080** (990.8 MiB);
  - closed-form maximum per free block: 524,288 (pair growth) + 2,056 + 524,288 (loop) + 1,048,576 (members growth) + 262,144 (inner) + 262,144 (order, sorted) + 131,088 (starts) + 524,288 (result) = 3,278,862;
  - for comparison: vtop 1,699 MB; real 207 MB.
- **Decode:** 201,326,448.
- **`verify_execution`:**
  - the audit (`verify/`) found every allocation sized by checked shape constants, none by the stream or the openings;
  - worst over 23,000 shapes: 2.54 MB summed;
  - proposed figure: **8 MB**, argued per site (`gk` at depth ≤ 36 not 63, `evaluate` at k ≤ 23 not 34, 16 B per E, Scaled tables only at ≥ 256 uses, geometric growth not per-insert regrowth).
- **Total:** 1,248.7 MB = 84.6% of H, margin **228 MB**. If the loop lemma only reaches 3S: 1,353 MB (margin 124 MB). At 4S: 1,457 MB (margin 19 MB).
- **Without the loop lemma** (pure vtop), the total is 1.91 GB, which does not fit.

## 4. What is proved in Lean (no sorry, axioms only propext, Classical.choice, Quot.sound)

- **`Canon.lean`:** `canon_init`, `firstFit_spec`, `allocate_canon`, `allocate_of_suits`, `deallocate_canon`, `deallocate_free`.
- **`Bound.lean`:**
  - `Canon.hi_le`, `stop_le_hi`: the top is the least bound of the live blocks;
  - `alloc_hi`, `dealloc_hi`: the vtop rules;
  - `alloc_le_suits`, `region_in_hole`, `freed_suits`: the placement and hole lemmas;
  - `alloc_ok`: no failure while top + s + 16 fits;
  - `copyLoop_hi`.
- Build: `lake build Rv64mc.Heap.Bound`, rc 0.
- **Not proved:** the real loop with `starts`, and the block-level composition. The composition is pure arithmetic over the proved vtop rules plus the loop lemma.

## 5. Verdict and the F1 contract shape

The bound closes numerically with a 228 MB margin. It closes in Lean once one lemma is proved: the `starts`-loop bound of `2S + 2056` (or 3S, which still fits), from any canonical state, by the sketch above. Its only ingredients are lemmas already proved: `alloc_le_suits`, `freed_suits`, `region_in_hole`, and the vtop rules.

F1 contract shape:

- **Allocator state:** a ghost `HoleList` with `Canon l live`, `HolesAt` in memory, and `used = Σ live`.
- **`alloc` and `dealloc` contracts:** the model's `allocate`/`deallocate` exactly, plus `Canon` preserved.
- **Every allocating function:**
  - given an entry top `τ` (`l.hi ≤ τ`) and ownership of the blocks it frees;
  - top ≤ `τ + P_f` throughout;
  - each block it returns ends at most `τ + D_f`;
  - entry blocks unchanged.
- **Callers** compose these with the vtop rules (the top is the max of the bounds of the live blocks).
- **Budget:** the no-abort budget is `alloc_ok`: `τ + P_f + 16 ≤ HEAP_END`.

The pilot must prove:

- `counting_sort`'s pass;
- the loop lemma;
- `block_members` at `D = 3,278,862` per free block;
- one `drop_glue`.

# Defence: batch H1 (the sort loop's bound in Lean)

New module `Rv64mc/Heap/SortLoop.lean`. It builds with `lake build Rv64mc.Heap.SortLoop` (rc 0, 1.7 s), has no sorry, and its axioms are only propext, Classical.choice and Quot.sound. The H0 statements are unchanged.

## Statement (the form F1 consumes)

`sortLoop S 2056 align k l x` runs `k` passes of `group_by_word`'s loop exactly in `bytecode.rs`'s order:

- `counting_sort` allocates `starts` (`vec![0; 257]` of `usize`, 2056 bytes);
- it allocates `sorted = items.to_vec()` (`S` bytes);
- it drops `starts` on return;
- `pairs = ...` drops the old copy.

The loop records the highest top after every allocation.

`sortLoop_hi`:

- **Assumes:**
  - `Canon l (x :: E)`, owning the input copy `x` of `S` bytes;
  - entry top `l.hi ≤ τ`;
  - `alignSize S = S`, `2056 ≤ S`, alignment dividing 8;
  - room `τ + 3S + 4200 ≤ heap end`.
- **Gives, for every `k`:**
  - top ≤ `τ + 3S + 2072` after every allocation;
  - the final copy ends ≤ `τ + 3S + 2072`;
  - `Canon l' (x' :: E)` on return, the entry blocks `E` untouched;
  - the same heap end.

## Proof

The window invariant: every byte of `[τ, heap end)` outside the current copy stays free, because a pass gives back everything except that the copy moves. Two helper lemmas (`Canon.alloc_free`, `Canon.alloc_le_region`) and three cases on the copy's address `a` then place `starts` and the next copy:

| case | `starts` lands | next copy lands | next copy ends at most |
| --- | --- | --- | --- |
| `a ≥ τ+S+2072` | at most `τ` | at most `τ+2056` | `τ+2056+S` |
| `τ+2072 ≤ a < τ+S+2072` | at most `τ` | at most `a+S` | below `τ+3S+2072` |
| `a < τ+2072` | at most `max(x.stop, τ)` | at most 2056 above that | below `τ+2S+4128` |

The last bound is within `τ+3S+2072` because `S ≥ 2056`.

**Why 3S and not the measured 2S+2056.** The 2S form needs to know which hole `starts` spoils. Holes of `S+8` bytes make that tracking fragile (case analysis in H0's notes). It remains unproved. For `S < 2056` (fewer than 129 pairs) the loop is charged by vtop, at most 8 × 4112 bytes.

## Numbers with the proved form

| item | bytes |
| --- | --- |
| per-block charge vs H0's E | +S+16 = +262,160 |
| `D` per free block | 3,541,022 |
| `Bytecode::new` (416 looping blocks) | 1,147,984,640 |
| + decode 201,326,448, + verify 8,388,608 (proposed), + `blocks` vec 12,288: **total** | **1,357,711,984** |
| share of H | 91.96% |
| **margin** | **118,683,024** (113 MiB) |

The verify figure is argued per allocation site in H0's audit; it is not proved.

## Not done

The block-level composition theorem was not written. On the model it needs `block_members`' whole allocation trace as a function of the block's contents: the doubling `collect` of `pairs`, the members loop with data-dependent tiny vectors and inner and outer growth, `order`, the 131,088-byte `starts`, `sorted`, the result, and the drop order. That is a transcription task of its own, not a small gap. What it composes is all proved:

- the vtop rules (`alloc_hi`, `dealloc_hi`) before and after the loop;
- `sortLoop_hi` for the loop, whose entry top is the vtop bound after the pairs' growth.

`D = 3,541,022` is that composition done by arithmetic.

# Defence: batch F1 (the heap framework's design)

Commits on `formal/rv64mc-heap-h0`, one per item. `campaign/faithful/heap-framework.md` is the argument; this records the decisions.

## Decisions

- **M1.** `sortLoop_hi` now takes any input block: it ends below `τ`, which is all the first pass needs. That is stronger than the requested `x.size ≥ S`. `copyLoop_hi` takes `suits x.size S`, which the `Filter` collect's `16 * cap` buffer meets. `sortLoop_vtop` gives the bound for every `S` (`τ + k (2056 + S)`). The 2S form stays open.
- **M2.**
  - The block bound is the vtop sum with the loop charged `max (3S + 2072) 32832`. The max makes it monotone in `m`, so each class's maximum sits at its largest `m` and `d`, and one evaluation per block suffices.
  - The position vectors are charged `min (16m) (8m + 24d)`, not `16m`: with `16m` the margin was 28 MB.
  - The total is checked by `decide +kernel` (no `native_decide`), and its theorems depend on no axioms.
  - The bound was checked against every block of 34 native traces: m and d read off each trace; the closest block comes within 16,848 bytes.
  - `newBound` adds one zero block's `starts` peak (131,088) that the Python first left out.
  - Result: maximum 1,427,069,568 at `k = 19`, margin 49,325,440 against `H`.
- **M3.** The allowance is 64 MiB, as asked; the audit supports it with a twentyfold margin. The proposal changes 6 allowance functions and leaves 7 allowances as they are, and the proposed values sum to 63.91 MB. Today's values at the shapes were evaluated in Lean (`blBud 6`, `gk 63`, `gk 36`, `vkB 27 12`, `gSum 400`).
- **M4.** `Frame.lean` imports `Rv64mc.Core.HoldsB` for `MachineState`, `Word`, `Reg` and `Env`, but changes nothing in `Core`. The ghost `live` is a parameter quantified outside `HoldsT`, since it is not a function of memory. `HeapPost`'s live set is exact up to permutation.
- **Nits.**
  - `firstFit_spec` lost its unused hypothesis `hmin`: a statement change, strictly weaker hypotheses.
  - `canon_init_guest` is the instance at the guest's heap.
  - The six helpers are pinned.
  - Lines are at most 120 characters; the review's count of 11 lines was in bytes.
- **P0.**
  - The brief notes that `counting_sort`, `group_by_word` and `block_members` are inlined into `Bytecode::new` (951 instructions), so the pilot proves cut-point regions, not function contracts.
  - The allocator's contracts are F2's: the pilot takes them as named hypotheses.
  - `ring_switch` is the over-2,000 function, chosen for its fewest back-edges.

## Open

- **The 2S loop form:** 109 MB of slack if proved; not needed.
- **The block composition theorem on the model:** P0 deliverable 3.
- **The allowance re-derivation of section 4**, done when phase P redoes the budget proofs for the faithful image.
- **F2:** the allocator's machine proofs against `HolesAt`.
- **The `Core` adaptation:** P0 deliverable 1.

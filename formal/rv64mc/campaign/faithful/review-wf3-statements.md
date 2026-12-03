# Review of wave F3's frozen statements (adversarial, statements only)

Worktree `leanVM-t9`, branch `formal/rv64mc-faithful-wf3`, head `c3bb430bba`. Scope: `StackOffsetsC`, `EqAboveC`, `EqKernelC`, `MultilinearEvalEC` (`Rv64mcFaithful/ProofF/Shared/Contracts/Multilinear.lean`), `PowersC` (`Shared/Contracts/Field.lean`), their representations (`Shared/Repr/Multilinear.lean`), bridges (`Shared/Lemmas/MultilinearArgs.lean`), the Python mirror (`contract-fuzz/contracts/field_f3.py`) and the defence (`wf3-defence.md`). Nothing edited or committed but this file.

**Verdict: not fit. One statement must change before a proof or a caller depends on it: `MultilinearEvalEC` is false as frozen (C1). `StackOffsetsC` (with the fix of `3c23e7f477`), `PowersC`, `EqAboveC` and `EqKernelC` are fit.**

## What was checked

- Each `Pre`/`Post`/`Out`/`P`/`D` against `crates/verifier/src/multilinear.rs` and `field.rs`, the Model mirrors (`Model.stackOffsetsRust`, `powersM`, `PlacementRust.eqAbove`, `eqKernelRust`, `multilinearEvalRust`), `CoreH/Contract.lean` (`ContractTH`, `ScopedTH`, `HeapW`), `Heap/Frame.lean` (`MayWriteH`, `Room`, `HeapStop`), and every rule of `WFcommon.md` sections 2 to 4.
- `lake build` of `Shared.Contracts.Multilinear`, `Shared.Contracts.Field`, `Shared.Lemmas.MultilinearArgs`: rc 0.
- The committed logs (`run_capture_f3_9802.log`, `_9709`, mutations `9702` to `9706`, model `9708`, `run_stack_offsets_unit_9801.log`) against the defence's quotes: they match.
- Reviewer's unit states on the image (`out/genF.elf`, `emu_fast.FastEmu` with `windows = True`, a fresh image heap, the contracts' own `pre`/`post` from `field_f3.py`), 32 states in `unit.py`, 18 no-`Room` states in `stops.py`, two dumps in `cex.py`. Scripts and logs are in the session scratch directory `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/wf3/` (`unit.py`, `unit.log`, `stops.py`, `stops.log`, `cex.py`, `cex.log`); it is not durable, so the states that matter are written out below. Command: `python3 -I <script> $PWD/campaign/faithful/contract-fuzz out/genF.elf` from `formal/rv64mc`, each under `timeout 600`, rc 0.

## Critical

### C1. `MultilinearEvalEC` is false: the result slot may overlap the table or the point, and the post restates both

`Shared/Contracts/Multilinear.lean:243-249` (`MultilinearEvalEPre`), `:253-256` (`MultilinearEvalEPost`), `:261-264`.

`MultilinearEvalEPre` asks `SlotH` of the 24-byte slot at `a0`, and `ESliceH` and `KeptH` of the table `(a1, a2)` and the point `(a3, a4)`. Nothing keeps the slot apart from either slice: `SlotH` admits the caller's stack or a block in use, `KeptH` (taken with `Out = False`) admits exactly the same places, and `SlotOut` is in the write set. The code stores the `Result` (tag, then the limbs or the error) at the slot on return; `MultilinearEvalEPost` then claims `ESliceH … mle m'` and `ESliceH … pt m'`. This is the defect fixed in `StackOffsetsPre` by `3c23e7f477` and already excluded in `EqKernelPre` (its fifth conjunct); it was not carried to the fourth contract with a slot and slices.

Counterexample states (fresh image heap: `live = []`, `own = []`, the one hole the whole heap; `sp = 0xbffff000`; function at `0x80002404`):

- **A (Ok path).** `a0 = a1 = 0xbffff040`, `a2 = 1`, `a3 = 8`, `a4 = 0`; `m[0xbffff040] = 5`, `m[0xbffff048] = 7`, so `mle = [e]` with limbs `(5, 7)`, `pt = []`. Every `Pre` conjunct holds: the slot is 8-aligned, in the stack window, at or above `sp`; `ESliceH` (aligned, in a window, at or above `sp`); `KeptH` (not below `sp`, not the allocator's static, not the heap); the empty point asks nothing. The run returns (`Model.multilinearEvalRust [e] [] = some e`). On exit `m[0xbffff040] = 0` (the `Ok` tag), `m[0xbffff048] = 5`, `m[0xbffff050] = 7`. `ResultEAtH` holds; `ESliceH env sp a1 a2 [e] m'` needs `m'[0xbffff040] = 5` and `m'[0xbffff048] = 7`: false.
- **B (Err path).** Same registers with `a2 = 3`, words `5, 7, 1, 2, 3, 4` from `0xbffff040` (`mle` of three elements, `pt = []`, the Model `none`). The run returns with `m[0xbffff040] = 1` (the `Err` tag), `m[0xbffff048] = 0`: the first element is no longer `(5, 7)`.
- **C (the point).** `mle` two elements at `0xbffff140`, `pt = [(11, 13)]` at `0xbffff040`, slot `0xbffff040`: `pre` holds, the run returns, `post` reports `table or point changed`.
- Control: the same with table, point and slot apart: `post` holds.

`unit.log`: `mle_e slot=table, mle=[(5,7)], pt=[]: Pre holds; run ret; a0 0; post table or point changed`, likewise for B and C; `mle_e apart: Pre holds; run ret; a0 0; post holds`. By the statement alone (not run), the same overlap is admitted with slot and slice inside one block in use (`SlotH`'s second case, `KeptH.of_block`).

**Why capture missed it.** `field_f3.py:330-334` mirrors the Lean `Pre` faithfully, defect included, and all 538 dynamic calls have the slot in the caller's stack and both slices in heap blocks.

**Fix** (`EqKernelPre`'s shape, one conjunct per slice, pointer conditions only in the nonempty case):

```lean
    KeptH env live [] (regs .x2) (regs .x13) (GenF.Layouts.E.byteSize * pt.length) ∧
    (mle = [] ∨ (regs .x10).toNat + GenF.Layouts.ResultE.byteSize ≤ (regs .x11).toNat ∨
      (regs .x11).toNat + GenF.Layouts.E.byteSize * mle.length ≤ (regs .x10).toNat) ∧
    (pt = [] ∨ (regs .x10).toNat + GenF.Layouts.ResultE.byteSize ≤ (regs .x13).toNat ∨
      (regs .x13).toNat + GenF.Layouts.E.byteSize * pt.length ≤ (regs .x10).toNat)
```

with the two checks added to `MultilinearEvalEC.pre` in `field_f3.py`, states A to C committed as a unit negative control beside `stack_offsets_unit.py`, and a second review round of the changed statement (`WFcommon` section 13). All four call sites (`verify_whir` in `VerifyStackedOpening`, `VerifyKeccak`, two in `VerifyBusBalance`) pass a slot in their own frame and heap slices, so the conjuncts cost them an `omega`.

## Major

### M1. The fuzz evidence does not meet `WFcommon` sections 3 and 5, in the ways that let C1 through

- **No mutation touches a `Pre` or a stop** (`WFcommon` section 3, the K2 rule). The five mutations change a reference value (`f3-so-log`, `f3-eqa-sel`, `f3-mle-ref`) or a peak (`f3-pow-P`, `f3-eqk-P`, caught by the top bound, not by a stop). `stack_offsets_unit.py` is the only `Pre` control, for one contract.
- **No stop was ever visited**: `run_capture_f3_9802.log` reports `0 in flight at the stop` for all five contracts, so `stop_exact` (`field_f3.py:176`) has never run on a state. Unit states are owed. The reviewer's `stops.log` (a heap whose only hole is its last `room` bytes) gives `a0 = 2` at the halt wherever the first or a later allocation fails and a return otherwise, for all five functions, including the mid-run failures (`eq_kernel` `n = 9` with room for the result but not the `Scaler` table; `multilinear_eval` `t = 1024` likewise): consistent with `HeapStop`, but it does not evaluate `Room` at `τ`, which the committed harness should.
- **Unreached paths**: every `multilinear_eval<E>` call in the log is `sizes ok` (the `Err` exit is never taken); no `stack_offsets` or `powers` call is empty; no `eq_above` call has `d = 0`. The reviewer's `unit.log` covers them and they pass (`mle_e` with `n = 64, t = 1` and with `t = 0, n = 0`; `stack_offsets []` with pointer `8` and `3`; `eq_above` with `d = 0`, with an empty point at pointer `8`, with `variables = 70 ≥ 64` and with `d = 70 > 64`; `stack_offsets` with sizes `65, 64, 130` for the masked shift; `eq_kernel` `n = 0`; `powers` `count = 0`). Commit an equivalent.
- **No random-state mode** (section 5: 2,000 cases where the function has a leaf's interface). All five do; a mode that draws the slot and the slices from the caller's stack and the blocks in use, overlaps included, finds C1 at once.

Fix: before the second round, add the `Pre` and stop mutations, the unit states above, and the random-state mode for the five contracts; state in the defence which Python line checks which Lean conjunct for all five (it does so only for `StackOffsetsPre`).

### M2. Callers hold the statement from before the fix; the defence's "no caller's state is excluded" is true but no caller's contract has been updated

`formal/rv64mc-faithful-wb2:Rv64mcFaithful/ProofF/Bus/Pending.lean:255-259` is `StackOffsetsPre` copied at `0cd273a88b`, four conjuncts, without the apartness that `3c23e7f477` added (`Shared/Contracts/Multilinear.lean:144-145`). `BusLayoutC`'s proof on that branch composes the old statement. At the merge the lead must re-point it at F's and `BusLayout` must discharge the new conjunct (its slot is in its frame, the sizes in a heap block: an `omega` over `env.layout`). The same will hold of every copy of `MultilinearEvalEPre` once C1 is fixed (tracks B, K, W per `waves.md:88`), and K2's own `Pending.EqKernelC` is already known to differ from F's (`review-wk2-statements.md:123`). Tell tracks B, K, L and W of both changes now; a caller's `Pre` that admits the slot inside a block shared with the slice would be unprovable against F's contract.

## Minor

1. **Panics excluded in `Pre` have no recorded discharge.** `EqAbovePre`'s `pl.variableCount ≤ pt.length` (`Multilinear.lean:181`) and `EqKernelPre`'s `pt.length < 64` (`:216`) exclude Rust panics the Model does not have (`eqAbove` gives `some 1`, `eqKernelRust` masks). That is the preferred form (`WFcommon` section 2), and the statements are true (`unit.log`: `eq_above v=4 n=3` and `eq_kernel n=64` halt, outside `Pre`). But `WFcommon` section 11 asks the defence which call-site fact discharges each `Pre` conjunct, and it does not say. `< 64` is immediate at every site (`Bytecode::evaluate`'s `require`, constant lengths in `keccak.rs` and `bus.rs:173`). `variables ≤ len` is not: B4 owes it for the pull and count layouts (`review-wb2-statements.md` R1-5), and W owes it at `StackWeight::evaluate` (`lib.rs:163`, the `QKECCAK` placement of `lib.rs:385` against the opening's point), where the Model's `x.take` also hides the following slice panic. List both as Model lemmas owed, in `status.md`, as the Rust-only-panic rule does for the `Fail` form.
2. **`status.md:56,58,62,63`** still say `(planned, waves.md 2.3)` and `todo` for the four frozen, fuzzed contracts.
3. **Defence drift.** The header says "in progress" and gives no head and no commit list (`WFcommon` section 11); section 1 quotes seed 9709 and "commit `0cd273a88b`" as the frozen state while the statement changed at `3c23e7f477`; section 2 says `ScalerNew/Cut.lean`'s `gsn` duplicates `Shared/Lemmas/StackWords.lean`'s, which head `c3bb430bba` removed; "re-passed inputs restated in each post" is claimed as checked for all five and is what C1 breaks.
4. **`Shared/Contracts/Field.lean:4-5`**: the module docstring says none of the file's contracts reaches the allocator and each never stops; `ESumChainC` and `PowersC` do.
5. **Capacity overflow and `Room`.** `PowersC`'s docstring (`Field.lean:22`) says `capacity_overflow` "has no `Room` either". That needs `env.alloc.top < 2^63` (for `count` in `[2^59, 2^60)` the byte size is below `2^64`), which `EnvH.layout` does not give; it holds at `AllocEnv.image`, which `Field.Powers.total_image` assumes. The same hypothesis will be needed by `eq_above` and `eq_kernel` (`n = 59`); say "at the image's allocator" in the docstrings.
6. **Bridges.** `KeptH` and `SlotH` ship `KeptH.zero` and `KeptH.of_block` only. Callers also need `KeptH` of their own frame (`sp ≤ a`, below the stack's top) and its monotonicity in the live set and in a lower `sp` (`review-wb2-statements.md:130` relies on it). Add `KeptH.of_stack`, `KeptH.mono`, `SlotH.mono` to `Shared/Lemmas/MultilinearArgs.lean` rather than let each track write its own.
7. **`StackOffsetsPost`'s tuple offset** (`Multilinear.lean:154`, the `usize` at `Vec.byteSize`) is read from the code, not from `GenF.Layouts`; true on this image (`unit.log`, capture) but a regenerated image can reorder the tuple silently. A `GenF.Layouts` entry for `(Vec<u64>, usize)` would pin it.

## Per contract

| contract | verdict | notes |
| --- | --- | --- |
| `StackOffsetsC` | fit (after `3c23e7f477`) | Fix verified: both overlap states meet the old `Pre`, fail the post, and are excluded by the new conjunct. Model agrees at sizes at and above 64. Empty slice asks nothing of its pointer (pointer `3` passes). `PanicBoundsCheck` is in the code and unreachable (`index < len`). |
| `PowersC` | fit | Proved (`Field.Powers.total_image`). No slice argument, so no overlap. Minor 5. |
| `EqAboveC` | fit | `Out = False`, so the restated placement and point follow from `KeptH`. Two-sided (`∃ v`, always `some` under `Pre`). Peak exact at `d = 0`. Minor 1. |
| `EqKernelC` | fit | Slot apart from the point in `Pre`. `eqKernelP`'s table term (`9 ≤ n`) matches `Scaler::new(r, 1 << k)` at `k = 8` and `scalerP`; one table live at a time. Minor 1, 5. |
| `MultilinearEvalEC` | **false** | C1. Otherwise sound: two-sided by `ResultEAtH`, `P = 0` exactly on the `Err` path (no allocation before `require`), table term `256 ≤ t / 2` is the first pass's. |

## Must change before proofs depend on the statements

1. `MultilinearEvalEPre`: add the slot/table and slot/point apartness conjuncts (C1), in Lean and in `field_f3.py`, with the unit negative control; second review round for that statement.
2. Fuzz obligations of M1 for all five contracts.
3. Notify tracks B, K, L, W of `StackOffsetsPre`'s fifth conjunct and of the coming change to `MultilinearEvalEPre` (M2).

# Round 2 (on `f671125ee2`)

Read-only as before; this section is uncommitted. Built `Shared.Contracts.Multilinear`, `Shared.Contracts.Field`, `Shared.Lemmas.MultilinearArgs`, `Shared.Contracts.StackPoint`, `Drop.DropGlueVecStackClaimsDefs`: rc 0. Re-ran `f3_states.py unit` and `stops` (rc 0, the committed summaries reproduce); read the committed random and mutation logs; did not re-run the 17,500-state random mode or capture. Reviewer's own states for the two drafts: `r2.py`, `r2.log` in the same scratch directory as round 1 (not durable; results below).

**Verdicts: (1) C1 fits. (2) M1 fits, two small gaps noted. (3) Minors 1 to 6 fit; 7 deferred. (4) `StackPointC` and `StackClaimsDropC` fit as statements; each owes fuzz evidence before it is frozen.**

## (1) C1: `MultilinearEvalEPre`: fits

- The two conjuncts (`Shared/Contracts/Multilinear.lean:254-257`) are the ones proposed: each slice apart from the 24-byte slot, only in the nonempty case. With them the post's two `ESliceH … m'` follow from `KeptH` (off the callee's stack, the allocator's static and the free heap) and from the frame missing `SlotOut`; nothing else is written.
- All four call sites meet them: `run_capture_f3_9908.log` has the four sites (`VerifyStackedOpening` `800074f0`, `VerifyBusBalance` `8001af28` and `8001afe0`, `VerifyKeccak` `800231e8`), 550 calls, each "slot caller stack, mle heap block, point heap block", `Pre fails 0`.
- The Python mirrors them (`field_f3.py`, `MultilinearEvalEC.pre`: `slot overlaps the table`, `slot overlaps the point`, on `a2 ≠ 0` and `a4 ≠ 0`).
- Counterexamples A, B, C and the one-block variant are unit states with expected verdict "fails" and are rejected (`f3_states.py unit`, first four lines); the apart control holds. Under `f3-mle-noapart` three of them are unsound again, so the conjuncts are what excludes them.

## (2) M1: fits

What was asked, and what is there:

| asked | delivered | verdict |
| --- | --- | --- |
| a `Pre` mutation | five (`f3-so-noapart`, `f3-eqk-noapart`, `f3-mle-noapart`, `f3-eqa-nov`, `f3-pow-hole`), one per contract, each with unsound states in its log (2, 1, 3, 1, 1) | fits |
| a stop mutation, states reaching the exact stop | `stops`: 26 states, 9 halts, `stop_exact` evaluated with `Room` at the state's `τ`; every function has a return at exactly `room = P + 16` (the tight side) and a halt below; mid-run failures for `eq_kernel` and `multilinear_eval`. `f3-stop-P`: 5 unsound | fits, gap a |
| unvisited paths | `Err` exits (three shapes, and with no room), empty inputs with dangling and unaligned pointers, `d = 0`, masked shifts, both excluded panics, `capacity_overflow` | fits |
| adversarial placement | `random`: slot and slices from the caller's stack and three blocks in use in 512-byte windows, rarely the callee's stack, the hole, unaligned; at least 2,271 `Pre`-holding states per contract, frame and `hi ≤ τ + D` checked on every return; its mutation run finds 15 unsound states in 1,500 | fits |
| Python line per Lean conjunct | the defence's table | fits: checked row by row against `StackOffsetsPre`, `PowersPre`, `EqAbovePre`, `EqKernelPre`, `MultilinearEvalEPre`; the conjuncts not listed (`len = |xs|`, element bounds, `ptr + size < 2^64`) hold by construction of the lists from memory or follow from the window |

Gaps (minor, no statement at stake):

- a. `f3-stop-P` is caught at 5 of the 9 stops, not at "every no-`Room` stop" as the defence says, and at none of `powers`' or `eq_above`'s (their one halt has `room = 32`, where even a quarter of the peak has no `Room`). Add one state each with `P/4 + 16 ≤ room < P`, so that the mutation shows those two stop checks are live.
- b. The unit mutation logs (`…_9902`) have 38 states, from before the six `stack_point` states were added; harmless.

## (3) Minors

1. Fits: `status.md`'s note lists the three excluded panics and who owes each.
2. Fits: the four rows name the contracts and say `fuzzed`.
3. Mostly: header rewritten with the commit list; it still gives no head hash ("in the coordinator's message"). Section 1b's "caught at every no-`Room` stop" is drift (gap a).
4. Fits. 5. Fits (both module docstrings).
6. Fits: `KeptH.of_stack`, `KeptH.mono`, `SlotH.mono` (`Shared/Lemmas/MultilinearArgs.lean:41-70`) are true, in the shape callers need (more blocks protected, a lower `sp`), pinned at `[propext, Quot.sound]`; the module builds.
7. Deferred (`GenF` is generated): the tuple offset in `StackOffsetsPost` stays read from the code; recheck on any regenerated image.

M2 (other tracks' copies) is with the coordinator; nothing to check here.

## (4) First round: the two drafts

### `StackPointC` (`Shared/Contracts/StackPoint.lean`): fits

Checked against the code (`800110d0`, 95 instructions) and `Model.PlacementRust.stackPoint`:

- ABI as stated (`a0` sret, `a1` `&Placement`, `(a2, a3)` the point, `a4` `stack_log`). Both placement words are loaded before any call or store outside the frame.
- `d = a4 - variables` wraps; `Pre`'s `variableCount ≤ stackLog` makes it the Model's truncated subtraction. `index >> variables` and the bit shifts are masked, as the Model's `% 64`.
- The selector loop tests at the bottom but is guarded (`bnez s2`); `d = 0` allocates nothing and passes the dangling `8` with length 0.
- `concat` is called on the two slices in the callee's frame. Its `Pre` (`ConcatSliceEC`) follows from `StackPointPre`: the point's `ESliceH` (monotone in `sp`), its `OffFree` from `KeptH`, its apartness from the slot from the last conjunct; the selector is a fresh block; `SretOk` from `SlotH`. `16 (n + d) ≤ 2^63 - 1` needs the heap's end below `2^63`, so at the image only, as for the other contracts (already in the module docstring of `Multilinear.lean`; say it here too).
  - **Correction (lead, after the stack_point proof worker; coordinator's round on the fix):** the step "its `OffFree` from `KeptH`" was wrong. `KeptH` is pointwise (each byte off the heap, the static and the callee's stack, or in some block in use), while `OffFree` asks the whole range off the heap and the static or inside one block in use. A point spanning two adjacent blocks in use, or straddling the heap's bottom from the input window, is `KeptH` and not `OffFree` (state: image allocator, `live = [⟨0x20000010, 16⟩, ⟨0x20000000, 16⟩]`, a 2-element point at `0x20000000`, `d = 0`), so `ConcatSliceEC`'s `Pre` did not follow from `StackPointPre`. Fixed by adding `(pt = [] ∨ OffFree env live (regs .x12) (16 |pt|))` to `StackPointPre`.
- Peak and drift `allocP (16 d) + allocP (16 (n + d))`: the selector is live across `concat` and freed after, so the result's block may end that far above `τ`. Exact at `d = 0` and at `n + d = 0`.
- The slot is apart from the placement and from a nonempty point, both restated in the post (the slot-apartness rule); an empty point's pointer is unconstrained; the placement is aligned, `ReadOk` and `KeptH`.
- Two-sided: the Model is total; the one Rust-only panic is excluded in `Pre` and listed as owed by `walk` in `status.md`.
- The call site (`extend_desugared`, 1,755 calls, the empty-point case included) meets `Pre`: slot and placement in the caller's stack, apart, the point in a heap block.

Reviewer's states (`r2.log`, the contract's own `pre`/`post`/`stop`): 4,000 random states with the slot, the placement and the point drawn from the caller's stack and three blocks in use so that they overlap, `variables` and `d` at and above 64, the excluded panic: `Pre` held at 2,532, 0 unsound. 15 no-`Room` states: 7 halts, all without `Room` (the selector's allocation, `concat`'s, and `capacity_overflow` at `d = 2^59` and above), returns at exactly `room = P + 16`: 0 unsound.

Owed before freezing (evidence, not the statement): commit a random-state mode and stop states for it, and a `Pre` mutation (drop the slot/placement apartness or `variables ≤ stack_log`); today its mutations touch only the reference and the peak.

### `StackClaimsDropC` (`Drop/DropGlueVecStackClaimsDefs.lean`): fits

Checked against the code (`80001ae8`, 102 instructions) and `StackClaimsAtH`/`StackWeightAtH`:

- The variant test: tag word negative and `tag ^ 2^63 = 0` is `Eq` (buffer `cap` at 8, `ptr` at 16); `= 1` is `Ring` (point at 8/16, coefficients at 32/40); anything else, nonnegative included, is `PlacedRing` (point at 0/8, coefficients at 24/32). This is `StackWeightAtH` with `GenF.Layouts.StackWeight` and `RingWeight` exactly; a `PlacedRing` whose point has capacity 0 has tag word 0 and takes the right arm.
- Every free is guarded by `cap ≠ 0`, of `16 cap` bytes (`80 cap` for the outer buffer), which is `BufH`'s block. The element loop is guarded by `len = 0`; the outer capacity is re-read from the header after the inner frees, and `HdrAtN` keeps the header out of `bs`.
- The consume rules: `bs.Nodup`, `bs ⊆ own`, `DropPost` (exactly `bs` gone, none left), `P = D = 0`, no stop; `toC` is proved. Same shape as the proved `VecPairsDropC`.
- Both `walk` sites meet `Pre` (13 calls); `drops-own-short` is caught.

Reviewer's states (`r2.log`): five unit heaps (empty with capacity 0; capacity 4 and length 0; an `Eq` of capacity 0; nine claims covering every variant with zero and nonzero capacities, `PlacedRing` with point capacity 0 included; the header inside a block in use). In each the run returns, the allocator ends with the one expected hole and `used` back to its entry value less the freed blocks, and the header is unchanged.

Notes:

- `RingWeightVecsH` is F's stand-in for track T's `RingWeightAtH`, which no branch has yet. `StackClaimsAtH` must be the predicate `walk`, `ring_switch`'s result and T's `drop<RingWeight>` use; reconcile at the merge (block order point then coefficients) before proofs on both sides depend on different ones.
- Owed before freezing: unit states like the five above and a random-state mode, committed (the defence already lists the random mode).

## Round 2 verdict per item

1. C1: fits.
2. M1: fits; add the two stop states of gap a and correct the defence's sentence.
3. Minors 1, 2, 4, 5, 6: fit. Minor 3: add the head hash. Minor 7: deferred, noted.
4. `StackPointC`: fits as a statement; before freezing, commit its random mode, stop states and a `Pre` mutation. `StackClaimsDropC`: fits as a statement; before freezing, commit unit states and a random mode, and reconcile `RingWeightVecsH` with track T.

**F3's five frozen statements now fit.**

# Round 3 (on `348c95a2a3`)

Read-only; this section is uncommitted. Built `Shared.Contracts.ExtendClaims`, `Shared.Contracts.StackPoint`, `Drop.DropGlueVecStackClaimsDefs` (and what they import): rc 0. Read the committed logs; ran no fuzz in this round.

**Verdicts: (1) every evidence item fits. (2) `ExtendClaimsC` fits as a statement; before freezing it owes the random mode below and three mutations, and one optional strengthening of its post.**

## (1) Evidence

| item | found | verdict |
| --- | --- | --- |
| `f3-stop-P` gap | `run_f3_states_stops_mut_f3-stop-P_9934.log`: 16 unsound; `powers` and `eq_above` each caught at `room 64` (`P/4 = 32`) and `room 512` (`P/4 = 256`), uncaught only at `room 32` where a quarter of the peak has no `Room` either | fits |
| `StackPointC` random mode | `run_f3_states_random_9927.log`: `sp` 3,500 states, `Pre` held at 2,066, 0 unsound | fits |
| `StackPointC` stop states | `run_f3_states_stops_9933.log`: 23 `sp` states (the brief says 21), 12 halts, 0 unsound | fits |
| `StackPointC` `Pre` mutation | `f3b-sp-noapart`: 1 unsound in `unit`, 13 in `random` | fits |
| `StackPointC` docstring | `Shared/Contracts/StackPoint.lean:13-15` says both size bounds hold only at the image's allocator | fits |
| `StackClaimsDropC` unit states | 14 `scd` states in `run_f3_states_unit_9931.log`: 10 holding (every variant, empty points, spare capacity, header in a block not owned), 4 excluded with the expected verdict | fits |
| `StackClaimsDropC` random mode | `scd` 3,500 states, `Pre` held at 2,751, 0 unsound | fits |
| `drops-own-short` | 9 unsound in `unit`, 352 in `random` | fits |
| `StackWeightAtH` on T's `RingWeightAtH` | `Shared/Repr/PendingRingWeight.lean`'s `RingWeightAtH` is identical, docstring included, to `Shared/Contracts/VecRuntime.lean` at `2c4ca03d4b` (extracted and compared as text); `formal/rv64mc-faithful-wt4`'s head has not changed that file since. `RingWeightOwnsH` wraps it with the point's blocks first, which is the order the drop and the round-2 unit heaps use | fits |
| `RingWeightVecsH` removed | no occurrence left under `Rv64mcFaithful` or `contract-fuzz` | fits |
| Minor 3, head line | names `f671125ee2` as the last reviewed commit and its own commit by reference; a file cannot carry its own hash | fits |

## (2) `ExtendClaimsC` (`Shared/Contracts/ExtendClaims.lean`): first round

Checked against the code (`800011b0`, 100 instructions), `bus.rs:113-116`, `Model.onStackRust` (`Model/Walk.lean:243`) and `GenF.Layouts`.

**L's copies are verbatim.** All thirteen definitions of `Multilinear/Pending.lean` (`TermAtH`, `FormAtH`, `FormsAtH`, `FormVecsAtH`, `FormSliceAtH`, `FlushesAtH`, `TableAtH`, `BusBlockAtH`, `OptPlacementAtH`, `LayoutAtH`, `HdrH`, `growsP`, `capTo`) are identical, docstrings included, to `Shared/Repr/Layout.lean` and `Shared/Contracts/Layout.lean` at `d8db14c30f`; `wl1b`'s head has not changed either file since.

**`Fail`: fits.** The code loads `placements.len` (`0x70` of the layout) and the claim's column (`0x18`) and branches to `panic_bounds_check` on `column ≥ len` (`bgeu`), for every claim the loop reaches, before it looks at the tag. `ExtendClaimsFail` is `∃ c ∈ claims, placements.length ≤ c.column`: the same condition (`ColumnClaimAtH` bounds the column below `2^64`, `LayoutAtH` gives the length word). A return means the loop reached every claim, so `¬ Fail` in `Post` is true; a stop is the panic or a failed allocation. The Model lemma (unreachable on decodable input) is listed for track E in `status.md`'s note. The boundary `column = len` is a unit state (`ext column past placements`, three placements, column 3).

**Two-sided and exact stop: fits.** `claims.filterMap (Model.onStackRust l)` is total, and under `¬ Fail` its `getD` is the code's indexed read. `ContractXTH`'s stop is `a0 = 2 ∧ (¬ Room ∨ Fail)`. The second Rust-only panic (`stack_point`'s wrapped length) is excluded by `Pre`'s last conjunct, which is exactly `StackPointPre`'s `variableCount ≤ stackLog` for each claim with a placement, and is listed as owed.

**Capacity: fits.** The code calls `do_reserve_and_handle(self, len, 1, 80)` only when `len = cap`, which gives `max (2 cap) 4` (80-byte elements, minimum 4): one step of `capTo`. The post pins `capTo cap₀ (|cs| + pushes)`, also right for no push (`|cs| ≤ cap₀`).

**Peak and drift: fits.** `growsP 80 cap₀ …` charges each regrowth's new block; `claimCost` is `stackPointP` at the claim's point length and `stack_log - variables`, summed over all claims (the selectors are freed but charged, which only raises the bound; the points stay). Under `Room` at that sum every allocation succeeds, so a stop without `Fail` has no `Room`.

**Windows, alignment, `OffFree`, apartness: fits.**
- The iterator's three words are loaded before any call: 8-aligned and `ReadOk 24` suffice. The layout word is not read when the array is empty.
- The claims' array (nonempty case only): 8-aligned, `ReadOk`, `KeptH`, apart from `self`'s header. It is read on every iteration, after `self`'s header and the heap have been written.
- The layout: 8-aligned, `ReadOk 192`, `KeptH`, apart from the header; the code reads `0x68`, `0x70`, `0xa8` (`Layout.placements + 8`, `+ 16`, `Layout.stack_log`) on each iteration.
- The placements' buffer and each claim's point buffer are blocks in use, not owned, apart from the header (heap blocks are aligned and in a window). `KeptH … live own` puts the array and the layout inside blocks not owned or outside the heap, so `self`'s buffers cannot overlap them.
- `self`: `HdrH`, `StackClaimsAtH … own`, `own.Nodup` (it frees its buffer on a regrowth); `Out` is the header.
- `stack_point`'s `Pre` at the inner call follows: slot (`sp + 8`) and placement copy (`sp + 0x50`) are in this frame and apart; the point is the claim's `Vec<E>` in a kept block; `variables ≤ stack_log` from `Pre`.
- Empty buffers: an empty placements vector is never dereferenced (every column fails the bound first); an empty point passes its dangling pointer with length 0, which `StackPointPre` admits.

**Findings.**

- **R3-1 (minor, optional before freezing).** The post does not restate the layout or the claims' array at `m'`. `walk` uses the layout after the loop and then drops the column claims. Both are recoverable from the frame (the array and the layout are `KeptH` and apart from `Out`; their blocks are in use and not owned), as `AddScaledC`'s `other` is, but that needs a `keep` lemma for `LayoutAtH` over ten vectors and one for `ClaimArrH`. Either add `LayoutAtH m' lp l bc lbs` and `ClaimArrH m' ptr claims cbs` to the post (the owner proves the frame argument once), or say in the docstring that the caller recovers them from `HeapW` and name the lemmas.
- **R3-2 (evidence).** The Python does not check `live'.Perm (bufs ++ live.diff own)` as the Lean states it: `bufs` returns only the blocks that are new, while the Lean's `bufs` is everything the result owns (kept inner buffers and an unregrown outer buffer included), and `f3_states.py`'s `ext` states check the frame and the top, not the live set. The conjunct is true by the argument above, but with `cs` nonempty no run has checked it. Capture's 12 calls come from one site.
- **R3-3 (evidence).** The only mutation is `f3b-ext-cap` (the post's capacity). None touches a `Pre`, the `Fail` or the stop.
- **R3-4 (evidence).** Of `LayoutAtH` the Python checks only the placements vector and `stack_log`, and of `lbs` only the placements' buffer. That is what the code reads; say so in the defence's conjunct table rather than "each Lean conjunct".

**What the random mode must cover** before `ExtendClaimsC` is frozen:

1. Placement: `self`'s header in the caller's stack and inside a block not owned; the claims' array and the layout in the caller's stack and in blocks; the header overlapping the array, the layout, a point's buffer and the placements' buffer (all rejected by `Pre`); rarely the callee's stack, a heap hole, an unaligned address.
2. `self` at entry: empty with capacity 0, full (`len = cap`), spare capacity, and nonempty with all three weight variants (so that the old elements and their buffers are checked across a regrowth).
3. Claims: a mix of `None` placements, `Some` placements, and columns at and past `placements.len()` in first, middle and last position; empty points with dangling pointers; `d = 0`; `variables` and `stack_log` at and above 64; a placement with `variables > stack_log` (rejected); enough pushes for two or more regrowths (0 to 4 to 8 to 16).
4. Room: heaps whose last hole ends just below, between and at each allocation of the run (each selector, each point, each regrowth), with and without a later `Fail`, so that the exact stop is evaluated on both disjuncts and on returns at `room = P + 16`.
5. Checks on a return: the whole of `StackClaimsAtH` for `cs ++ pushes` (old elements included), the capacity pin, the live set against the allocator's hole list as `Perm (bufs ++ live.diff own)` with the Lean's `bufs`, provenance, `hi ≤ τ + D`, and the frame over the caller's stack, the layout, the claims' array and every block not owned.
6. Mutations: one `Pre` (drop the header/array apartness, or the `variables ≤ stack_log` conjunct), one `Fail` (`<` for `≤`, caught at `column = len`), one stop (`Room` at a fraction of `extendP`).

## Round 3 verdict per item

1. `f3-stop-P` gap: fits. `StackPointC` evidence and docstring: fits. `StackClaimsDropC` evidence: fits. `RingWeightAtH` copy: verbatim, fits; `RingWeightVecsH` gone. Minor 3: fits.
2. `ExtendClaimsC`: fits as a statement on all four points asked (`Fail` with `¬ Fail` in `Post` and the lemma listed; `capTo`; windows, alignment, `OffFree`, apartness; two-sided, exact stop). L's copies: verbatim. Before freezing: the random mode above (R3-2), the three mutations (R3-3), the conjunct table corrected (R3-4), and R3-1 decided either way.

# Round 4 (on `45b39957cb`), evidence only

Read-only; this section is uncommitted. Built `Shared.Contracts.ExtendClaims` after the merge of the faithful branch: rc 0. Read the committed logs and `f3_states.py`'s `ext_heap`, `go_ext_random`, `live_post`, `go`; ran no fuzz.

## R3-1: the restated post: fits

`ExtendClaimsPost` ends with `ClaimArrH m' (m.getMem (regs .x11)) claims cbs ∧ LayoutAtH m' (m.getMem (regs .x11 + 16#64)) l bc lbs`; `cbs`, `bc`, `lbs` are now `∀` arguments of `ExtendClaimsC`, and `Pre` binds `ptr` and `lp` by `let` to the same two entry words.

- **True, by the frame.** Every word either predicate reads is outside `HeapW … Out`: the array (when nonempty) and the layout's 192 bytes are `KeptH` and apart from the header, which is all of `Out`; every buffer they point into is a block of `cbs.flatten ++ lbs`, in use, not owned and apart from the header (a vector of capacity 0 owns no block and has no element to read); `bc` is only a word of the layout. An empty array's `ClaimArrH` is the bound `ptr < 2^64` and `cbs = []`.
- **Well-formed.** The two `let`s scope over the rest of `Pre`; `Post` names the same objects through `m`, the entry memory. Making the blocks ghost arguments is the right way to let the post name them; the caller supplies what it already holds (`ColumnClaimsAtH`'s and `LayoutAtH`'s blocks). Nothing else in the statement changed.

## R3-2: the random mode: fits

`run_f3_states_random_ext_9941.log`: 3,500 states, `Pre` held at 2,199, 1,124 returns, 1,075 stops, 0 unsound. Against the six points:

1. Placement: header, array and layout each in the caller's stack or the spare block, rarely the callee's stack, a hole or unaligned; the header on the array, the layout, the first point's buffer, the placements' buffer. Covered.
2. `self`: empty (capacity 0 or 2), full, spare capacity, all three variants. Covered.
3. Claims: `None`, `Some`, columns at and past the length in any position, empty points, `d = 0` (`variables = stack_log`), `stack_log` 63 to 70, up to 13 pushes (capacities 0, 4, 8, 16). Covered.
4. Room: half the states with a last hole of 16 to 4,784 bytes; both disjuncts of the stop are exercised (the `Fail` and the stop mutations are each caught on these states). Covered.
5. Checks on a return: header, capacity pin, old elements' 80-byte records word for word, pushed claims against the port, frame over the caller's stack and every block not owned, `hi ≤ τ + D`, and the live set. Covered but for one small hole, below.
6. Mutations: R3-3.

**The live-set check tiles the heap.** `live_post` takes the Lean's `bufs` (every block the result's `StackClaimsAtH` owns, read at the return), adds the entry's blocks not owned, rejects a repeat or a `buf` that was in use and not owned, and requires that these blocks and the allocator's hole list, sorted, cover `[BOT, TOP)` with no gap and no overlap. That is `live'.Perm (bufs ++ live.diff own)` together with the provenance clause: a block wrongly kept, wrongly freed or of the wrong size breaks the tiling. `f3b-ext-bufs-short` (136 unsound of 143 returns; the other 7 own nothing) shows it is live.

Small hole (not blocking): the contents of `self`'s old inner buffers (the points and coefficients of the weights already in `cs`) are not compared after the call. The frame sweep skips owned blocks and the post compares only the outer records. The code never writes them (it frees only the outer buffer; the allocator writes only free holes), so the conjunct is true; add the word-for-word comparison when the file is next touched.

## R3-3: the mutations: fit; `f3b-ext-noapart` is a weak signal, sufficient with one addition recommended

| mutation | kind | unsound | reading |
| --- | --- | --- | --- |
| `f3b-ext-fail-lt` | `Fail` | 59 | every stop at `column = len` judged without `Fail`: strong |
| `f3-stop-P` | stop | 7 | stops with `Room` at a quarter of `extendP`: adequate |
| `f3b-ext-cap` | post | 143 of 143 returns | strong |
| `f3b-ext-bufs-short` | control of the live set | 136 | strong |
| `f3b-ext-noapart` | `Pre` | 1 | weak, see below |

`f3b-ext-noapart` admits 8 more states (304 against 296); 6 of them stop and 2 return, and 1 of the 2 is unsound (`claim 2 value differs`: the header's store lands in the array). So the mechanism is the right one, but the count rests on a 3% branch of the generator, and the unit state meant for it, `ext self header inside the claims (excluded)`, is rejected for another reason (`block 20000010+80 not in use`, `run_f3_states_unit_9931.log:70`), so it does not exercise the conjunct at all. The conjunct itself is not in doubt (the code reads the array on every iteration after writing the header). Recommended, not blocking: one deterministic unit state with the header on a claim of the array in the caller's stack, ample room and at least one push, whose expected verdict is `self header overlaps the claims` and which is unsound under the mutation; and raise the generator's `hdr = 'arr'` share.

## R3-4: the defence's table: fits

The table (section 1d) now maps each `ExtendClaimsPre` conjunct to its Python check and says that of `LayoutAtH` and `lbs` only what the code reads (the placements' vector, its buffer, `stack_log`) is checked, the rest following from the frame. That matches `field_f3b.py`. `status.md:61` still says "draft until the evidence check of round 3": update it at the freeze.

## Verdict

R3-1 fits, R3-2 fits, R3-3 fits, R3-4 fits. Two follow-ups, neither a condition: the unit state for the header/array apartness, and the comparison of the old inner buffers.

**ExtendClaimsC frozen.**

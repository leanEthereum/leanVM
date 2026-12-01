# Defence: wave 8, track P6 (the bus), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t11`, branch `formal/rv64mc-partial-p6`. Base `654872d65`. Head `682b7cc38`. Commits:

* `8a67e8f19` feat(formal): closure 0 (155) builds its `ColumnClaim`, windowed
* `8a9e07aa8` feat(formal): `Vec<ColumnClaim>::from` (154) makes a vector of the two claims, windowed
* `732c8875b` feat(formal): `Placement::stack_point` (131) returns the Model's stacked point, windowed, under `variables ≤ stack_log`
* `134ddc7ad` feat(formal): `ColumnClaim::on_stack` (130) writes `Model.onStackRust`'s answer, windowed, with no non-environment hypothesis
* `682b7cc38` style(formal): lines within 120 columns (`ColumnClaimW`, `OnStackW`)

Paths below are relative to `formal/rv64mc/`.

## Claims common to the batch

* Files: `git diff 654872d65 --name-status` prints `M README.md`, `M notes/status.md` and `A` for `Proof/Bus/ColumnClaimW.lean`, `Proof/Bus/ClaimsFromW.lean`, `Proof/Bus/OnStackW.lean`, `Proof/Multilinear/StackPointW.lean`, `Table/BusP8P6.lean`, `Table/MultilinearP8P6.lean`. No existing Lean file, statement, spec or proof changed.
* No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, no raised `maxHeartbeats` or `maxRecDepth`. Pinned `[propext, Classical.choice, Quot.sound]` by `#guard_msgs`: `ColumnClaimW.total`, `ClaimsFromW.total`, `StackPointW.total`, `OnStackW.ok_atW`, and every `Table` theorem (`BusP8P6.columnClaimF`, `columnClaimW`, `claimsFromF`, `claimsFromW`, `onStackW`; `MultilinearP8P6.stackPointF`, `stackPointW`).
* Every `Table` theorem's only hypotheses are `hnext`, `hend` (the allocator's two facts, `rfl` at `Rv64mc.env`).
* Evidence, after the last edit, from `formal/rv64mc`: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.BusP8P6` (imports every new module, `MultilinearP8P6` included) gives `Build completed successfully (5464 jobs).`, exit status 0; no warning from the new modules. `awk 'length > 120'` over the new files prints nothing; no U+2013/U+2014.

## The pattern

As tracks P3 to P5: where the total proof can carry the values, a functional total contract `FnT` (`HoldsT … PreF PostF Out AbortStop`, `PreF := XT.PreT ∧` the values' precondition, `PostF := XT.PostT ∧` the functional post), then `specW` by `holds_abort_code` (`ofT`). Where only the steps' post changes, the steps are proved to a raw post (`PostR`, `ExtraQ`) and `Isa.TContract.mono` turns it into the functional one (`post_of`), so the executor never sees Model terms.

## D1. `verify_bus_balance::{closure#0}` (155), `Proof/Bus/ColumnClaimW`

* **What**: `PreF pt := ClaimPreT ∧ SliceArgs EListAt m a2 a3 (pt.map limbs)`; `PostF pt := ClaimPostT ∧ Spec.Bus.ColumnClaimAt env m' a0 (claimOf pt regs)`, `claimOf pt regs = ⟨a1.toNat, pt, ofLimbsW (a4, a5)⟩`. `total_raw` is `ColumnClaimT.total`'s script to `PostR` (`ClaimPostT`, the point's buffer below `NEXT` when empty, and the copied bytes: the six header stores apart from the fresh block, `memcpy`'s `CopyPostT`, the source kept by the nine prologue saves and `alloc`'s frame). `post_of` builds `ColumnClaimAt` (`EBufW.of_copy`, `limbs_ofLimbsW`).
* **Why the value as `ofLimbsW (a4, a5)`**: the caller passes words loaded from `memory`'s buffer; `limbs (ofLimbsW w) = w` makes `EAt` exact, and `ofLimbsW (limbs v) = v` gives the caller's Model value back.
* **Pre at the call sites** (`python3 campaign/scripts/sites2.py closure0`; the third hit, `VerifyWhirVerifyStackedOpeningClosure1` 730, is another function, `Idx.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.Closure0` in `Gen/Link/Verifier/Whir.lean:71`): `verify_bus_balance` steps 189 and 225 (template instruction numbers 190 and 226 in `VerifyBusBalance.lean`): `a0 = sp + 0x2c8` (the frame), `a1 = 2`, `3`, `a2` the GKR point's buffer (`x9`; `sp + 0xf0` reloaded), `a3` `log_memory` / `log_bytecode` (`x19`), `a4, a5` loaded from `sp + 0xc8, 0xd0` (and the final counters). `ClaimPreT` is what `BusBalT` discharges today. `SliceArgs` of `point.take log_memory`: the point's `EListAt` restricted by `EBufW.take`, the length after the bounds check (`memory_low = &point[..log_memory]`). Argued: 48 is class C.
* **Post users**: `verify_bus_balance` (48), the claims' `ColumnClaimAt` in `BusResultAt.claims` (class C).

## D2. `Vec<ColumnClaim>::from` (154), `Proof/Bus/ClaimsFromW`

* **What**: `PreF c0 c1 := FromPreT ∧ sp ≤ a0 ∧ a1 % 8 = 0 ∧ ArrayAt 48 ColumnClaimAt m a1 [c0, c1]`; `PostF := FromPostT ∧ LiveVecAt env 48 (ArrayAt 48 ColumnClaimAt) m' a0 [c0, c1]`. No new steps: `FromPostT` already states the copied bytes; `claim_copy` reads a byte-copied claim as the same claim (column, point header and value are copied words, `word_copy`; the point's elements are kept by `HeapKept.of_frame`, since the call writes only the slot, in the caller's frame).
* **Why `sp ≤ a0`**: `FromPreT`'s `SretPre` allows a heap slot below `NEXT`, which could overlap a claim's point buffer; with the slot in the frame, `HeapKept.of_frame` applies. **Why `a1 % 8 = 0`**: `getMem_of_bytes` needs both ends aligned.
* **Pre at the call site**: one, `verify_bus_balance` instruction 182: `a0 = sp + 0x1f8`, `a1 = sp + 0x2c8`, both in the frame (so `sp ≤ a0`; `0x2c8 = 8 · 89` and `sp` 16-aligned). `ArrayAt … [c0, c1]` is what `try_map` (153) leaves at `sp + 0x2c8`: owed by 153's functional contract (not done).
* **Post user**: `verify_bus_balance`, the claims vector to which the two later claims are pushed (`grow_one` 62).

## D3. `Placement::stack_point` (131), `Proof/Multilinear/StackPointW`, and a finding

* **Finding**: `Spec.Multilinear.StackPoint.spec` does not bound `variables` (`a1`). The code computes `stack_log - variables` as a word (template instruction 10, `sub x15 x15 x11`), the Model (`PlacementRust.stackPoint`) as a truncated `Nat`. For `variables > stack_log + 2^63` the word is below `2^63`, `selector_point` returns that many coordinates and `StackPoint.Post` (the Model's, with `0` coordinates) is false of the result. Corroborated by the total contract: `StackPointT.PostT` states the result's length as `a4 + (a5 - a1).toNat` (word difference), and by `StackPointB`'s docstring ("where `variables` exceeds `stack_log` it wraps"). Argued from the template and `StackPointT.PostT`, not refuted by a machine-checked run (`Core/LocalRun` runs no calls; the `DigestScratch` technique, `HoldsT.of_holds` of `StackPointT` and `StackPoint.spec` at a crafted entry, would refute it). Consequence: `Table/Bus.onStack` (130), whose only non-environment hypothesis is `StackPoint.spec`, is vacuous as an instance; row 130 says so.
* **What**: second contract `PreF pt := StackPointT.PreT ∧ SliceArgs EListAt m a3 a4 (pt.map limbs) ∧ a1.toNat ≤ a5.toNat`, `PostF := StackPointT.PostT ∧ StackPoint.Post`. `total_raw` re-runs `StackPointT.total` with `concat` through `ConcatSliceEW.FnT` at the slices `[pt, selOf regs]` (sealed `CatPreF`, `CatQ`), `selector_point` through `SelectorPointT.SpecT` (its post already states `selectorPointRust`), the entry registers fixed by a ghost `r0` (`regs = r0` in the pre, so the slices are known before the run); the return `finW` carries `ExtraQ` (the fresh `Vec` of `pt ++ selOf regs`, word difference and `variables & 63`). `post_of` gives `StackPoint.Post` (`BitVec.toNat_sub_of_le`, `Nat.and_two_pow_sub_one_eq_mod`).
* **`ConcatSlice.Pre` at `concat`'s call** (proved in `total_raw`): slice 0 the point, kept from the entry by `F4` (`EBufW.frame`), aligned and owned (`OwnSlice.frame`) unless empty; slice 1 the selector point's buffer, read through `VecAt` at `sp + 8`, kept across the four stores of the slices' array (`Keeps.setMem`, the buffer fresh below `heapEnd`), aligned by `BufT` (capacity at least the length), owned since below `NEXT`.
* **Pre at the call site**: one, `on_stack` (130): discharged in Lean by `OnStackW.ok_atW` (D4).
* **Post user**: `on_stack`, the `Eq` weight's point.

## D4. `ColumnClaim::on_stack` (130), `Proof/Bus/OnStackW`

* **What**: `PreW l c := OnStack.Pre ∧ ExtraW` (sealed: `OnStackT.PreT ∧ Bound l ∧ Windows`), `Bound l`: every placement's `variables ≤ stackLog`. `ok_atW` is `OnStack.ok_at`'s partial proof (`rv_auto`/`rv_sym`) with `stack_point` through `HoldsW (StackPointW.PreF c.point) (StackPointW.PostF c.point)`: the four new pre goals are the slot `a0 + 8` in a window and aligned (from `OnStackT.PreT`), the point `OwnSlice` (framed), `variables ≤ stack_log` (the placement's words, `Bound` at `l.placements[c.column]`), and `Windows` at the callee (`Windows.after` over the three saves, then `Windows.callee`); the Live goal of the first contract is gone; the post's FreshVecE is now `hret1_24`. `ofT` combines `OnStackT.specT` and `okW` by `HoldsT.holds_and_out` (the code map, `PostT`), then `Holds.mono` to `PreW` and `PostW := OnStack.Post ∧ OnStackT.PostT`.
* **Table**: `BusP8P6.onStackW` from `BusT7c.onStack`, `MultilinearP8P6.stackPointW`, `Table.Runtime.panicBoundsCheck`: no hypothesis but `hnext`, `hend`. Row 130 now names it; the old `Table/Bus.onStack` is left.
* **Pre at the call site** (`sites2.py onStack`: one, `extend_desugared` (64) step 19, `a0 = sp + 8`, `a1 = x21` the claim, `a2 = x9` the layout): `OnStackT.PreT` is what `ExtendDesugaredT`'s total proof discharges (it takes `OnStackT.specT`); `OnStack.Pre` the first contract's; `Bound` is new and owed by the layout's builder: a fact of `build_layout`'s stacking (every committed column's variables at most `stack_log`), not checked in Lean. `Windows` from the caller's.
* **Post user**: `extend_desugared` (64), the stack claims for WHIR (class C).

## Not done

* `try_map` (153): not started (budget). Approach: `TryMapT` re-run with values as D1 (the two clones' `memcpy` bytes, `values[0]`, `values[1]` loaded words), over its three parts (`fin` from 134, `mid` from 96, `total`): `PostR` adds the two claims' copied bytes and value words, `post_of` gives `ArrayAt 48 ColumnClaimAt [⟨0, pt, v0⟩, ⟨1, pt, v1⟩]`, which is what D2's `PreF` asks. Values: `EListAt` of `vs` at the values vector, two words each.
* `framework` closure (158): not started (budget). The steps are one executor run through five calls at `maxHeartbeats 1600000` (`FrameworkT.total_raw`). Plan: a ghost-free `dot` contract with values, `DotOwnT.specT` at `elemsAt m a0 n`, `elemsAt m a2 n` (as `DotSafeT.dotSafe`, but keeping `Dot.Post`), so the executor needs no ghosts; then prove `elemsAt` of the three stack arrays (`[(1,0), pc, gpow 0]`, `[(2,0), mi, mc, mem0, mem1]`, `[(4,0), bi, bc]`) by reading their `setMem` chains, and the weights' prefix by the frame. Post: `frameworkRust ws mem mi bi bs pc mc bc = some fp ∧ EListAt m' ptr (fp.map limbs)` (`some`: the code checks `weights.len() ≥ 5`, `memory.len() ≥ 2`, so `dotRust_eq` applies). Likely needs the run cut at each `dot` call to stay under the budget.
* `bus_layout` (150): not started (budget; `BusLayoutT` is 1031 lines with two loops). Spec against `Model.busLayoutRust`: the result's depth word and the two `Vec<Placement>` of `(sizes.zip offsets)` split after the framework's; needs `stack_offsets`' (174) functional contract (C: `Spec/Multilinear/StackOffsets`, total `StackOffsetsT` safety only).
* Not refuted by a run: D3's finding.

## Item 2: plan for `table_sumcheck` (54), `verify_gkr_grand_products` (152), `verify_bus_balance` (48)

Shared: the hybrid route, each as a functional total contract (`FnT`, values carried through the existing total parts and their cut invariants) plus `holds_abort_code`. The transcript's state is threaded as `Model.TState` through each sealed call; the specs are already stated against `Model.tableSumcheckRust`, `Model.verifyBusBalanceRust` (`Spec/Bus/TableSumcheck`, `VerifyBusBalance`, with `BusR.specR`'s added apartness), and need writing for 152 against `Model.verifyGkrRust`.

### Callee contracts

| function | needs | functional contract present | missing |
| --- | --- | --- | --- |
| 54 | `sumcheck` 85, `next_scalars` 44, `Form::evaluate` 146, `Table::constraints` 145, `n_constraints` 49, `from_elem::<E>` 58, `from_elem::<Option<E>>` 84, `reserve` 38, `dot` 28, `E::mul` 25, `memcpy` | 44 (A, `TranscriptP8P2h`, windows-free: needs `holds_and_out` with its total), 146 (`formEvaluateWE`), 145 (`constraintsW`), 49 (A), 84 (`fromElemOptionEW`), 38 (`reserveEA`), 28 (`dotOwn`/`DotOwnT`), 25 (A) | **85 `sumcheck`** (C, `Sumcheck.specS` unproved), **58 `from_elem::<E>`** (C) |
| 152 | `sumcheck` 85, `GenericShunt::next` 171 (over `next_scalars`) and 172 (over the children), `poly_eval` 108, `concat` 110, `from_iter` 141, `samples` 132, `grind_check` 51, `grinding_bits` 50, `Sponge::sample` 52, `next_scalar` 109, `do_reserve` 39, `reserve` 38 | 108 (`polyEvalOwn`), 110 (`concatVecW`), 141 (`pointSomeW`), 132, 51, 50, 52, 109 (A, windows-free), 39 (`doReserveA`), 38 | **85**, **171**, **172** (D: specs to write, the shunt's residual and the `next_scalars` state) |
| 48 | 152, 54 is not called (walk calls it), `bus_layout` 150, closures 155 (done), 158, `try_map` 153, `from` 154 (done), `grow_one` 62, `bus_grinding_bits`, `grind_check`, `samples`, `sample`, `next_scalar(s)`, `index_mle` 156, `sumcheck` 85, `eq_kernel` 137, `dot`, `Bytecode::evaluate` 161, `concat` 87, `gpow` 157, `from_elem::<Form>` 159, `from_elem::<Vec<Form>>` 160, `constant`, `add_scaled` 163, `Form::evaluate` 146, `padding_weight` 164, `eq_above` 101, `E::sum` chain 34, `E::mul`, `reserve` | 155, 154, 87 (`concatSliceW`), 163 (`addScaledW`), 146, 101 (`eqAboveW`), 34 (`sumChainW`), 156/164 (`…Own`), 157, constant (`constantSelfW`), 62 (A) | **152**, **150**, **153**, **158**, **85**, **137** (C, `EqKernel.specR`), **161** (C), **159**, **160** (D) |

### Cut points (reuse the total parts' cuts; each part's invariant gets a values conjunct)

* **54** (`TableSumcheckT/*`, 15 parts, 4166 lines): `Ent` (max of heights, `vec![None; n]`, `sumcheck`: the `TState` after it), `Point` (challenges reversed: `EListAt` of `rev`), `W` (weights: `vec![ONE; T]`, the `eq` products, two nested `Total.loop`s; the value is a fold of `E::mul`), `R`/`RA`/`RB`/`RL` (rows: `point[..h].to_vec()` bytes as D1, `next_scalars(width)` with the `TState` threaded per row), `TF`/`TA`..`TE` (terminal loop: `n_constraints`, `constraints`, `dot`, `Form::evaluate` per form, `dot`, `E::mul`; the accumulator against `tableSumcheckRust`'s fold), `Ret`. Values to carry: the `TState`, the point, the weights, the rows' `(point, values)`, the accumulator.
* **152** (`GkrT/*`, 14 parts, 3592 lines): `Entry` (two roots), the layer loop (`Head`: grind, sample, `poly_eval`; `Children`: the shunt over `next_scalars`; `Products`/`ProductsLoop`/`ProductsOk`: fold of products, only when `checked`; `Values`/`ValuesLoop`/`ValuesOk`: `samples` and the shunt over the children, `poly_eval`; `Tail`: `concat(samples, challenges)`), `Fin`. The layer loop's invariant gains the claim, the point and the `TState` matching `verifyGkrRust`'s layer recursion (a Model lemma restating it as a loop is the first item).
* **48** (`BusBalT/*`, 60 parts, 12886 lines): existing cuts `C1Inv` (364), `C2Inv` (532: the four claims and two `index_mle`s), `BInv` (728: bytecode share, `sumcheck`, the checked branch with `eq_kernel`, `dot`, `Bytecode::evaluate`), `LInv k` (954: side loop head), `OInv` (1686), `FInv`. Values: `TState`, weights, beta, the GKR triple, `memory`, the claims (`ColumnClaimAt` via 153, 154, 155 and `grow_one`), the bytecode point, the forms (`FormsAt` via 159, 160, 163, `constant`) and totals per side (`sideRust`), the framework fingerprints (158).

### Batch split (proposed)

1. **P6 batch 2**: the remaining leaves 153, 158, 150 (with 174 `stack_offsets` functional if missing), as in "Not done".
2. **Transcript batch (another track, prerequisite)**: `sumcheck` 85 (`specS` proved, windowed) and the two `GenericShunt::next` 171, 172 (specs and proofs); `eq_kernel` 137 (`specR`), `from_elem::<E>` 58, `Bytecode::evaluate` 161; `from_elem::<Form>` 159 and `::<Vec<Form>>` 160 (layout track).
3. **54** in two batches: (a) `Ent`, `Point`, `W`, `R*` with the `TState`; (b) `T*`, `Ret`, `Table` theorem.
4. **152** in two batches: (a) the Model's layer loop lemma, the spec, `Entry`, `Head`, `Children`; (b) `Products*`, `Values*`, `Tail`, `Fin`, the loop.
5. **48** in three batches: (a) to `C2Inv` (grind, samples, GKR, claims, `index_mle`s); (b) to `LInv 0` (bytecode share, checked branch, framework, forms init); (c) the side loop (`SideT*`, `SideB*`, `SideE*`) and `Ok`, `Fin`, `Table` theorem.

## Where to look hardest

* D3's finding and `StackPointW.post_of`: that `PreF`'s `a1 ≤ a5` is exactly what makes the Model's truncated difference the word difference, and that `selOf`'s shift (`(a1 &&& 63).toNat`) is the executor's form (`hret1_16` in the trace).
* `OnStackW.Bound`: a new obligation on `extend_desugared`'s callers' layout; check it is a true invariant of `build_layout` (`stack_log` the stacked log size, at least every block's `variables`).
* `StackPointW.total_raw`'s `regs = r0` ghost: `total` instantiates `r0 := regs` (`rfl`), so `PreF` is not strengthened.
* `ClaimsFromW.PreF`'s `sp ≤ a0`: stronger than `FromPreT`'s `SretPre`; the one call site passes a frame slot.
* `ColumnClaimW.total_raw`'s bytes bullet: the nine prologue saves (top - 72 down to top - 8) are apart from the source because the source is below `NEXT` (`BufT` when the length is not `0`).

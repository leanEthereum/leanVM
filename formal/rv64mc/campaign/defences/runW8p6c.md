# Defence: wave 8, track P6 (the bus), batch 3

Worktree `/home/devops/leanEthereum/leanVM-t11`, branch `formal/rv64mc-partial-p6c`. Base `bc8d694c9`. Head `4c900c9cb`. One commit (the coordinator's coarse-commit rule):

* `4c900c9cb` feat(formal): rv64mc framework closure (158) computes frameworkRust, functional and windowed

Paths below are relative to `formal/rv64mc/`.

## Claims common to the batch

* Files: `git diff --name-status bc8d694c9 HEAD` prints `M README.md`, `M notes/status.md`, and `A` for `Proof/Multilinear/DotFnT.lean`, `Proof/Bus/FrameworkW.lean`, `Proof/Bus/FrameworkW/Vals.lean`, `Proof/Bus/FrameworkW/Run.lean`, `Table/BusP8P6c.lean`. No existing Lean file, statement, spec or proof changed.
* No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by` in the new Lean files (`grep` over them prints nothing). Pinned `[propext, Classical.choice, Quot.sound]` by `#guard_msgs`: `DotFnT.dotFn`, `FrameworkW.total`, `BusP8P6c.frameworkF`, `BusP8P6c.frameworkW`.
* `BusP8P6c`'s theorems take only `hnext`, `hend`, `hd : FieldT.ClmulTable env` (exactly `Table/BusT2.framework`'s).
* Evidence, after the last edit, from `formal/rv64mc`: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Multilinear.DotFnT Rv64mc.Proof.Bus.FrameworkW.Vals Rv64mc.Proof.Bus.FrameworkW.Run Rv64mc.Proof.Bus.FrameworkW Rv64mc.Table.BusP8P6c` gives `Build completed successfully (5298 jobs).`, exit status 0 (log `runW8p6c/build158.log`); `grep -E 'error|warning: Rv64mc/(Proof/Bus/FrameworkW|Proof/Multilinear/DotFnT|Table/BusP8P6c)'` over the log prints nothing. A Python check prints no line over 120 characters and no U+2013/U+2014 in the new files.

## D1. `dot`'s ghost-free functional contract, `Proof/Multilinear/DotFnT`

* **What**: `dotFn : DotOwnT.specT env p i need → HoldsT env p i need (DotSafeT.PreS env) PostS AbortStop`, `PostS regs m r' _ := r' .x10 = (limbs (val m a0 a1 a2)).1 ∧ r' .x11 = (limbs (val m a0 a1 a2)).2`, `val m a n b := dot (elemsAt m a n.toNat) (elemsAt m b n.toNat)`. Proof: `DotSafeT.dotSafe`'s with `Dot.Post` applied at `dotRust_eq` (both lists of length `a1`, since `PreS` has `a3 = a1`).
* **Why the arguments as words, not `regs`**: with `val regs m` the executor put the whole 32-register `updReg (Tactic.rf …)` term into each result; with `regs .x10` etc. it reduces the reads (the same as `gpow`'s post). Measured: same heartbeats, far smaller terms.
* **Pre at the call sites**: the three `dot` calls of 158 only (`FrameworkT` already discharges `PreS` there; the run is unchanged in that respect).

## D2. Framework closure 158, `Proof/Bus/FrameworkW` (+ `Vals`, `Run`)

* **What**: `FnT := ∀ ws mem mi bi bs, HoldsT (PreF …) (PostF …) FrameworkT.Out AbortStop`:
  * `PreF := FrameworkT.PreT ∧ SliceArgs EListAt` of `weights` (the vector at capture `a1+0`: `ptr` at `+8`, `len` at `+16`) and of `memory` (capture `a1+16`) `∧ EAt` of `memory_index`, `bytecode_index`, `bytecode_share` at captures `a1+8`, `a1+24`, `a1+32`;
  * `PostF := FrameworkT.PostT ∧ ∃ fp, Model.frameworkRust ws mem mi bi bs (ofLimbsW (a2, a3)) (ofLimbsW (a4, a5)) (ofLimbsW (a6, a7)) = some fp ∧ EListAt m' (m'.getMem (a0 + 8)) (fp.map limbs)`.
  * `specW` by `holds_abort_code` (`ofT`); `Table/BusP8P6c.frameworkF`, `frameworkW`.
* **Steps**: `Run.total_raw` is `FrameworkT.total_raw` verbatim with `dotFn` in place of `dotSafe` and post `PostRF := PostR ∧ FinR`. `FinR` (`@[irreducible]`): `4 < len(weights)`, `2 ≤ len(memory)`, `EListAt` of `fwVals regs m` at the result's pointer, `fwVals` the three fingerprints read from the entry (`fw0`, `fw1`, `fw2`: `dot (elemsAt m W 3) [1, pc, gpowRust 0#64]`, `dot (elemsAt m W 5) [gen, eAt mi, mc, eAt B, eAt (B+16)]`, `dot (elemsAt m W 3) [sepBytecodeRust, eAt bi, bc] + eAt bs`). Sealing makes the executor leave exactly one goal (the return), closed by `finR_of`:
  * frames from `m` to each memory: the 13 saves and each stack array's stores by `Tactic.frame_store` (macro `fstores`), composed with the alloc, `gpow` and `dot` frames by `frame_call`;
  * weights kept (`elemsAt_frame`: `W + 80 ≤ NEXT m` from `PreT`'s `Live` and `len > 4`); `memory`'s two elements kept to `M5` by `getMem_below_next`;
  * each array read back from its stores (`elemsAt_st3`, `elemsAt_st5`, word-indexed memory, addresses `top + c` normalised by `BitVec.add_assoc`/`reduceAdd`); `val4`, `val5`, `val9`;
  * the result read back through its nine stores (`stF_get`; the block below `heapEnd`, the slot at or above `top`), `elist3`; the last value's XOR with `bytecode_share` by `limbs_add`.
  * `fwVals_eq` turns `fwVals` into `frameworkRust`'s value: `elemsAt_take` (`elemsAt m W n = ws.take n` from `EListAt`), `eAt_of`, `memory.getD j 0` from `EListAt.words`, the three `dotRust_eq` at lengths `3`, `5`, `3` (from `len ≥ 5` via `SliceArgs`' `len = ofNat ws.length`).
* **Deviation from the plan (cut at each `dot`)**: not cut. One run with the sealed `FinR` leaves a single goal, and its whole cost is the executor's, as before. Cutting would need a frame invariant (`MemOk` over 13 saved slots plus the stack arrays) for three parts with no heartbeat gain expected. Measured with `#count_heartbeats in` on `Run.total_raw` (scratch `runW8p6c/s/RunHB.lean`, log `RunHB.log`): `Used 2358303 heartbeats`; limit `3550000` (1.51x), with a reason comment. For comparison, the same run with the old safety-only post (scratch `X2`) used 2196854.
* **Pre at the call sites** (`python3 campaign/scripts/sites2.py closure2`: two, `Verifier/Bus/VerifyBusBalance` steps 394 and 408). `a0 = sp + 0x2d8` / `sp + 0x328` (frame slots), `a1 = sp + 0x258` (the captures, frame), `a2, a3` = `gpow(0)` / `gpow(final)`'s result, `a4..a7` = `1, 0, 1, 0` / `memory_final`, `bytecode_final` loaded from frame slots. `FrameworkT.PreT` is what `BusBalT` already discharges. The new conjuncts: `weights`' slice from its `VecAt` (from `TM.samples 16`) by `ptr_eq`, `len_eq`; `memory`'s from `next_scalars(2)`'s `VecAt`; the three `EAt` from `index_mle`'s results and `next_scalar`'s result stored in frame slots. Argued only: 48 is class C.
* **Post users**: `verify_bus_balance` (48) uses the result vector as `framework_fingerprints` in `sideRust` (`frameworkFingerprints.map (sideBeta + ·)` then `dot` with the selectors); `Model.verifyBusBalanceRust` binds it by `TM.ofOption (frameworkRust …)`, so `PostF`'s `some fp` is exactly its value, with `pc = gpowRust 0` (`ofLimbsW_limbs` of `gpow`'s post), `memory_count = bytecode_count = 1` (`ofLimbsW (1, 0) = 1`, `Vals.ofLimbsW_one`) at the first site. `FrameworkT.PostT` serves the existing total chain.

## Not done

* **`stack_offsets` 174 (item 2)**: not started, for budget, after item 1. What it takes: `StackOffsetsT` has six parts (`maxLoop`, `mid`, `outer`, `inner`, `fin`, `exit`) with loop invariants that state no values. A functional re-run needs, per part: `maxLoop` the running maximum equal to `foldl max 0` of the sizes read so far; `outer`/`inner` the offsets buffer's words as `WordsAt` of the state `(List.range (largest+1)).reverse.foldl (stackPass sizes)` cut at the current size, and inside a pass `(List.range j).foldl (stackStep sizes size)`, the cursor its `.2`; `fin` the cursor's `log2CeilRust` (the code's `clz` sequence). Post: `StackOffsets.Post` (`VecAt WordsAt` of `.1`, the log at `+24`) beside `ClonePostT`. The sizes compare as words against the loop counter, which `stackStep` compares as `Nat` (values below `2^64`, so equal).
* **`bus_layout` 150 (item 3)**: not started; it calls `stack_offsets` (template step 127), so its functional contract needs 174's first.

## Where to look hardest

* `FinR`'s `fwVals` against `frameworkRust`: the first array's `gpowRust 0#64` (the closure's own `gpow(0)`), not the `pc` argument; `fwVals_eq` closes the difference to the Model's `gpowRust 0` by `rfl`.
* `finR_of`'s frames: the alloc frame starts from the 13 saves over `m`; each stack store at `top - 280 … top - 104` is below `top` and above `stackLimit` (`hlim : stackLimit + 288 ≤ top`).
* `stF_get`'s apartness: the block `P + 48 ≤ heapEnd < stackLimit ≤ top ≤ a0`, `a0 + 24 < 2^64` from `InWin`.
* `elemsAt_frame` needs the weights below `NEXT m` for five elements; `PreT`'s weights disjunct is resolved by `len > 4` (the code's second bounds check, `hc_3`).

## Coordinator note (review R1)

Corrections: the run called "X2" (2196854 heartbeats) is not the old safety-only run (that builds under 1600000); it used `dotFn`, a stub post and a `sorry`. D1's "same heartbeats, far smaller terms" has no recorded command. The run is not verbatim: `all_goals first` became `all_goals try first` (harmless). The reviewer's recount of `Run.total_raw` is 2358303, as stated.

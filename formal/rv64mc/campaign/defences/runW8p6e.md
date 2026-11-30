# Defence: wave 8, track P6 (the bus), batch 5

Worktree `/home/devops/leanEthereum/leanVM-t11`, branch `formal/rv64mc-partial-p6e`. Base `5b1b2585b`. Head `881b61250`. Commits, one per function:

* `e68bd7656` feat(formal): GenericShunt over multilinear_eval (172), functional and windowed
* `0484c56a4` feat(formal): next_scalars (44) states its error's payload, not Ok's niche
* `dae61b535` feat(formal): GenericShunt over next_scalars (171), functional and windowed
* `6c2d02619` feat(formal): from_iter over Option<E> (141) places an empty result's pointer below NEXT
* `83b6f1b3f` feat(formal): verify_gkr_grand_products (152) computes verifyGkrRust, functional and windowed
* `881b61250` feat(formal): table_sumcheck (54) functional groundwork: statement and the mirror's run split

Paths below are relative to `formal/rv64mc/`. Logs are in this directory. Parts were written by sub-agents against statements I fixed (`Spec/Bus/VerifyGkr`, `ShuntScalarsW/Defs`, `ShuntEvalW/Defs`, `GkrW/Defs`, `GkrW/Run`) or that the agent owning the preceding cut published first (`DInvF`, `GInvF`, `TInvF`); I reviewed the statements, resolved the findings they raised, and built and committed everything.

## Claims common to the batch

* Files: only `README.md` and `notes/status.md` modified; everything else added (`git diff --name-status 5b1b2585b HEAD`). No existing Lean file, statement, spec or proof changed; no `Core/` or `Tactic/` file touched.
* `grep -nE "sorry|admit|native_decide|bv_decide|implemented_by|^axiom|trace_state|count_heartbeats"` over every new Lean file prints nothing. A Python scan finds no line over 120 characters and no U+2013/U+2014.
* `#guard_msgs in #print axioms` pins `[propext, Classical.choice, Quot.sound]` on every end theorem and every `Table` theorem: `ShuntEvalW.total`, `MultilinearP8P6e.shuntEvalF`/`shuntEvalW`; `NextScalarsPE.okE`, `TranscriptP8P6e.nextScalarsE`; `ShuntScalarsW.total`, `BusP8P6e.shuntScalarsF`/`shuntScalarsW`; `FromIterOptE.total`, `RuntimeP8P6e.pointSomeE`; the 152 parts (`ent_okF`, `fin_okF`, `err_okF`, `okr_okF`, `hd_okF`, `c1_okF`, `ch_pushF`, `ch_loopF`, `prod_okF`, `Pr.pl_loopF`, `Pr.pe_okF`, `va_okF`, `vl_loopF`, `val_okF`, `tl_okF`, `lp_loopG`, `lp_loopF`), `GkrW.total`, `BusP8P6eG.verifyGkrF`/`verifyGkrW`.
* `Table` theorems take only environment facts, each as the total one of the same function: 172 `hdiv`, `hnext`, `hend`, `hd` (clmul); 44E and 171 `hd` (keccak), `hnext`, `hend`; 141E `hnext`, `hend`, `from_iter`'s bound (`InData`); 152 exactly `BusT7c3.verifyGkrGrandProducts`'s (`hnext`, `hend`, keccak, clmul, `hdiv`, `hfd`).
* Heartbeats: four raises, all in 152, each with a reason comment, measured by `#count_heartbeats in` on a scratch copy importing `Mathlib.Util.CountHeartbeats` and checked by `lean-check.sh`, the limit about 1.5x: `hd_okF` 274575 (412000), `c1_okF` 215227 (323000), `va_okF` 332307 (500000), `vl_loopF` 214479 (320000). Recorded in the 152 commit message.
* Evidence, from `formal/rv64mc` with `LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots`, each `timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build … > log 2>&1; echo rc=$?` before its commit:
  * `Rv64mc.Proof.Multilinear.ShuntEvalW Rv64mc.Table.MultilinearP8P6e`: rc=0, `Build completed successfully (5406 jobs).` (`build172.log`)
  * `Rv64mc.Table.BusP8P6e Rv64mc.Table.TranscriptP8P6e Rv64mc.Proof.Bus.ShuntScalarsW Rv64mc.Proof.Transcript.NextScalarsPE`: rc=0, `(5464 jobs)` (`build171.log`)
  * `Rv64mc.Proof.Runtime.FromIterOptE Rv64mc.Table.RuntimeP8P6e`: rc=0, `(5220 jobs)` (`build141.log`)
  * `Rv64mc.Table.BusP8P6eG Rv64mc.Spec.Bus.VerifyGkr` (imports every 152 module): rc=0, `(6180 jobs)` (`build152.log`)
  * No error and no warning from the new modules (the only warning in the logs is `Proof/Field/Reverse.lean`'s module-system note).

## Two-sided posts (coordinator's completeness rule)

Every new post is an equality of the whole outcome, not one-directional: `VerifyGkr.Post`, `ShuntScalarsW.Step`, `ShuntEvalW.Step` match on the mirror's `Option`; the `some` arm states a `VecAt` (whose `cap_lt : cap < 2^63` keeps the slot's first word off `usize::MAX`, the `Err`/`None` niche) or `OptionEAt (some v)` (tag `Some`), the `none` arm the niche or `None` tag. So the binary returns `Err` (resp. `None`) exactly when the mirror fails. `NextScalarsPE.PostE` keeps `NextScalars.Post` (already two-sided) and adds the payload.

## D1. 172, `GenericShunt` over `multilinear_eval::<E>`: `Proof/Multilinear/ShuntEvalW` (+ `Defs`)

* **What**: `PreF c pt := ShuntEvalT.PreT ∧ (cursor ≠ end → ESl (cursor) c) ∧ ESl (point's header) pt ∧ residual apart from the slot ∧ sp ≤ shunt`; `PostF := ShuntEvalT.PostT ∧ (cursor ≠ end → Step c pt) ∧ (cursor = end → residual's first word kept)`, `Step` the match on `multilinearEvalRust c pt` (`Some v` and residual kept / `None` and residual's first word ≠ `ResultUnit.Ok.tag`). `ESl h xs`: `SliceArgs EListAt` at the header's pointer and length, the elements `Live`.
* **Finding (sub-agent, before the proof)**: my first `PreF` (without the last two conjuncts) was false of the binary: (1) `PreT` never makes the residual apart from the slot, and the `Some` branch stores the slot's tag `1` at `out + 0`, so with `res = out` "residual kept" fails; (2) the cursor's store (instruction 15, before the call) may land inside a vector's elements, as `Obj` allows the shunt below `NEXT`, so the callee runs on changed data. Fixed by the two conjuncts; both hold at 152's sites (residual `sp + 0xf8`, slots `sp + 0x88`/`sp + 0x120`, shunts `sp + 0xb8`/`sp + 0x88`, all 152's frame).
* **Steps**: `ShuntEvalT`'s run with `multilinear_eval` through `MultilinearEvalEW.FnT`; `esl_keep` across the prologue's frame stores, `esl_store` across the cursor's store (shunt at or above `sp`). After the call the branch contradicting the mirror is closed by `Whir.ResultEAt`'s tags; `ResultEAt none` gives `Err.f0 ≠ Ok.tag`, the word the code copies into the residual.
* **Pre at the call sites** (`sites2.py`: 152 steps 318, 354): discharged in Lean by `GkrW/ValuesCalls.seF` from `VInvF`'s children (`ESl` at `q + 24 j`) and the samples' header, the frame offsets above.
* **Post users**: 152's values loop (`vl_loopF`): `Step` gives the value pushed or the `G = none` error path.

## D2. 44 with the error's payload: `Proof/Transcript/NextScalarsPE`

* **What**: `specE := ∀ t, Holds (NextScalars.Pre t) (PostE t) Out`, `PostE := NextScalars.Post ∧ (mirror none → slot + 8 ≠ usize::MAX)`. Partial, windows-free, a second contract beside `NextScalars.spec` (A).
* **Why**: 171 copies `next_scalars`' error into its residual, and 152's residual check (`ne residual, -1`) is what sends a failed child to `Err`; without the payload fact the code could continue with fewer than three children (review R1-1 of `runW8b2c2.md`).
* **Steps**: `NextScalarsP`'s `first_ok`, `loop` unchanged; only the exit (`fin_okE`): its `Err` branch is taken exactly when the residual's first word is not `-1`, and copies that word to `slot + 8`.
* **Pre at the call site**: `NextScalars.Pre`, the first contract's; 171 discharges it (D3). **Post user**: 171.

## D3. 171, `GenericShunt` over `next_scalars`: `Proof/Bus/ShuntScalarsW` (+ `Defs`, `Call`, `Body`, `Tail`)

* **What**: `PreF t := ShuntScalarsT.PreT ∧ TranscriptAt (shunt[0]) t ∧ InFrame sp (shunt[0]) 360 ∧ ProofSafe ∧ Apart slot 24 residual 16 ∧ sp ≤ shunt ∧ sp ≤ slot ∧ sp ≤ residual ∧ sp ≤ size word`; `PostF := PostT ∧ (start < end → Step) ∧ (¬ start < end → transcript at t ∧ residual kept)`; `Step` the match on `TM.nextScalars (cntW m a1).toNat` (`cntW = 1 <<< (size &&& 63)`, the code's shift): `FreshVecE` of the scalars at the slot, transcript at `t'`, residual kept; or `None` (`usize::MAX`) with residual's first word ≠ `Ok.tag`.
* **Findings (sub-agent, against my first `PreF`)**, each fixed by a conjunct, each true at 152's sites (slot `sp + 0x108`/`0x120`, shunt `sp + 0xb8`/`0x88`, residual `sp + 0xf8`, size word `sp + 0x68`, all 152's frame):
  * slot and residual could be heap words inside the proof's stream (`ObjT` gives only `Owned`, apart from the transcript and the proof's 48-byte header): the shunt's stores would break `TranscriptAt`; hence `sp ≤ slot`, `sp ≤ residual` (and `sp ≤ shunt` for the start's store);
  * the size word could lie in 171's own frame, which the prologue's saves overwrite before the count is loaded; hence `sp ≤ size word`;
  * the residual apart from the slot (the slot's stores).
* **Steps**: `ShuntScalarsT`'s parts re-run (`entryF`, `callF`, `bodyF`, `finF`, `tailF`, `keptF`); `next_scalars` through `NextScalarsT.specT` combined with `specE` (`HoldsT.of_holds_out`, `Call.sealedF`); the count word proved `cntW`; on `Err`, `fresh_cap` refutes the mirror's `some`; on `Ok` the header copied gives `FreshVecE` from the entry.
* **Pre at the call sites**: discharged in Lean by `GkrW/ChildCalls.ssF` (152's `c1_okF`, `ch_loopF`). **Post users**: 152's children (`CInvF`, `DInvF`).

## D4. 141 with the empty pointer placed: `Proof/Runtime/FromIterOptE` (+ `Defs`)

* **Finding (152's head)**: `Sumcheck.PreS` asks the equalities' buffer `Live ∨ InStatic` even when empty; at 152's first layer the point is empty and `from_iter`'s functional post (`NewVecOptE`) says nothing of the empty result's pointer. Second contract `FnT`: `FromIterOptW.FnT`'s post and `xs = [] → vecPtr ≤ NEXT`. True: the code stores the dangling `8`, and `NEXT ≥ 2^28` (`Windows.next_ge`).
* **Steps**: `FromIterOptW.total` with its tail re-run (`tailE`). **Pre**: `FromIterOptW.PreF`, unchanged. **Post user**: 152's `hd_okF` (`sumcheck`'s `PreS`).

## D5. 152, `verify_gkr_grand_products`: `Spec/Bus/VerifyGkr`, `Proof/Bus/GkrW` (+ 22 modules)

* **Spec** (new; 152 was class D): `Pre t := TranscriptAt (a2) t ∧ Objects` (transcript and 64-byte slot `InFrame`, `ProofSafe`, slot apart from transcript and proof); `Post t` the match on `(verifyGkrRust a1.toNat).run t`: `some ((count, point, values), t')` gives `FreshVecE` of the point at `a0`, `EAt` of the count at `a0 + 24`, `FreshVecE` of the values at `a0 + 40`, `TranscriptAt t'`; `none` gives `usize::MAX` at `a0` (`ResultGkr.Err.tag`). `Out` = `GkrT.Out`.
* **Contract**: `FnT := ∀ t, HoldsT (GkrT.PreT ∧ Pre t) (GkrT.PostT ∧ Post t) GkrT.Out AbortStop`, `specW` by `holds_abort_code`.
* **Run** (`GkrW/Run`, `Layer`): `verifyGkr_run`, `gkrLoop_zero`, `gkrLoop_pos`, the layer split as `afterSample`, `afterSumcheck`, `afterChildren` (`GDefs.afterChecked` once the check passed), `RestL layer k tj` the rest of the run after a layer's prefix `k`; `G t regs` the whole run, carried at each cut as `finR (cntR R) (rest from the current state tj)`, the count root in `(x27, x26)` (spilled to `sp + 0x20`/`0x10` in the products and reloaded).
* **Cut invariants** (each `GkrT`'s and values): `HInvF` (head 162: values `vs` at `(x24, x23)`, point at `(x25, x20)`, `TrW tj`, grind count `0` in `x11` and `sp + 0x38`), `SInvF` (246: combiner at `sp + 0x50`/`x22`, claim, challenges), `CInvF` (362), `DInvF` (404: three children `ESl` at `sp + 0xe8`'s buffer, residual the `Ok` niche, or residual not the niche and `G = none`), `GInvF` (574), `TInvF` (756: new values fresh, samples `y ≠ []`, challenges), `OInvF` (814), `XInvF` (error starts: `G = none`), `FInvF` (78: `Post`).
* **Findings and decisions during the run**:
  * `HInvF` first lacked the grind count (`x11 = 0` and its slot `sp + 0x38`, reloaded on the back edge): added; `grinding_bits(2) = 0` (`gb0`) at the entry.
  * The point's buffer `Live` (from_iter's `PointSome.Pre`) is not derivable from a capacity-0 header: taken as an extra antecedent of `hd_okF` (GkrB's D4), supplied by the entry (pointer `8`) and the tail (the nonempty concat result, hence `TInvF`'s `y ≠ []`).
  * Both grinds are of `0` bits (`gb_step`: numerator at most `4`), so `grind_check` never fails; its `Err` paths are refuted.
  * Products: `checked = false` skips to 574; otherwise the products folded (`E::mul`'s functional total contract), `poly_eval` at the combiner compared with the claim: equal to `GInvF`, else 882 with `G = none` (`Pr.ac_none`).
  * Values: the shunt's `None` with the residual still the niche only at the end; `Va.Below` (children's, samples', challenges' elements below the values block, allocated after them) keeps them across the loop's stores.
* **Pre at the call site** (`sites2.py verifyGkrGrandProducts`: one, `VerifyBusBalance` step 99, `a0` a frame slot, `a2 = x22` the transcript, `a1` the depth): `GkrT.PreT` as `BusBalT` discharges it; `VerifyGkr.Pre`'s `TranscriptAt t` and `Objects` are 48's own transcript and frame slot (`InFrame`, `ProofSafe` from 48's spec). Argued only: 48 is class C.
* **Post users**: 48 (`Model.verifyBusBalanceRust` binds `verifyGkrRust pushLayout.depth`: the count root, the point (its `take log_memory`), the values (`tree_values[side]`)); `Post` gives exactly those with the transcript.

## Not done

* **`table_sumcheck` 54 (item 2)**: groundwork only (`Proof/Bus/TableSumcheckW/Defs`, `Run`; build `lake build Rv64mc.Proof.Bus.TableSumcheckW.Run Rv64mc.Proof.Bus.TableSumcheckW.Defs` rc=0, `build54.log`). `FnT := ∀ …, HoldsT (TableSumcheckT.PreT ∧ TableSumcheck.PreR …) (TableSumcheckT.PostT ∧ TableSumcheck.Post …) TableSumcheckT.Out AbortStop`; `Post` is two-sided (match on the mirror). `Run`: `tableSumcheck_run` (pinned), `afterPoint`, `afterWeights`, `rowsFrom` with `rowsFrom_drop`/`_end`, `afterRows_run`, `termsFrom` with `termsRust_eq`, `tableWeightsRust_fold`. The 15 parts were not re-run (budget).
  * Callees with functional contracts ready: 84 `fromElemOptionEF`, 85 `sumcheckF`, 58 `fromElemEF`, 25, `memcpy`, 49 (totals give values), 44 (total with `NextScalars.spec`), 146 `formEvaluateFE` (index bound `< 2^64` to check from `LiveFormAt`), 145 (`ConstraintsOwnT.SpecT` with `constraintsF` by `of_holds_out`).
  * **Gap (finding for the next batch)**: the form powers' `dot(form_powers, forms[t].map evaluate)` may have unequal lengths (`PreR` does not tie `fps.length` to each `forms[k].length`); the mirror is then `none` and the spec demands `Err`, the code aborts (allowed by `AbortStop`), but `DotOwnT`'s post (`Dot.Post`) is one-directional and gives no equal-length fact on return. Fix: a second `dot` contract whose post adds `xs.length = ys.length` (its return path already has it), preferred over a new `PreR` conjunct.
  * Owed facts: the widths table equals `tableWidthsRust` (`decide`); a public `(t.constraints cs).length = t.nConstraints` over `TableRust` (the Model's lemma is private).
  * Per-cut values for the re-run (from the groundwork agent's report): `L1` running max, `S44` the max, `S65` the sumcheck result and claim with `G` as `afterPoint`, `L2` the reversed prefix, `S142` the point and `rowsFrom`, `L3`/`L4` the weights' folds (`wVar`, `wUpd`), `L5` the rows so far with `rowsFrom_drop`, `S264` `point.take h`, `S270` the width, `L6` the terms accumulator (`termsFrom`), `L7` the forms evaluated so far, `TE` `termStep`, `ok928`/`fin_ok` the result or `G = none`.
* `specW` to the existing `TableSumcheck.specR` (the `Out` inclusion and `Windows`) is not written.
* The call sites' new preconditions are argued for 48 (class C); 171's, 172's and 141E's are discharged in Lean inside 152.

## Where to look hardest

* `VerifyGkr.Post`'s `some` arm: `FreshVecE` from the entry's memory `m` (at depth 0 the point has capacity 0, the values the entry's `alloc(48)`).
* `GkrW/Layer.lean`'s `RestL` and the products' `restL_afterChildren`: the `whenChecked` arm when `checked = false`.
* `ShuntScalarsW.PreF`'s five new frame conjuncts against 152's sites (`ChildCalls.ssF` discharges them).
* `Va.Below` and `vl_loopF`'s residual-niche invariant.
* `hd_okF`'s extra `Live` antecedent: supplied in `lp_loopF`'s loop predicate by `ent_okF` and `tl_okF`.

## Coordinator note (review R1)

Clean. `Spec/Bus/VerifyGkr.spec` is unproved and unused (its `Pre` lacks `GkrT.PreT`'s alignment, `InWin` and ownership, so it may be unprovable); the contract to use is `GkrW.FnT`/`specW`. `ProofSafe` at 48's call comes from `BusR.PreR` (`specR`), not `VerifyBusBalance.Pre`.

# Defence: wave 8, track P6 (the bus), batch 7: `verify_bus_balance` (48)

Worktree `/home/devops/leanEthereum/leanVM-t11`, branch `formal/rv64mc-partial-p6g`. Base `7b2eb7da3`. Head 478cf878e. Diff `7b2eb7da3..478cf878e`. Commits:

* `e3721fc81` feat(formal): rv64mc verify_bus_balance (48) functional joins, prologue and composition
* `e7c4ecc53` feat(formal): rv64mc verify_bus_balance (48) error paths and result's stores with values
* `52143b124` feat(formal): rv64mc verify_bus_balance (48) side loop's corrected joins and tail with values
* `f64cf53c0` feat(formal): rv64mc verify_bus_balance (48) block loop's first parts with values
* `e61ca6ee7` feat(formal): rv64mc verify_bus_balance (48) side body's Model facts and keep
* `14f418d33` feat(formal): rv64mc verify_bus_balance (48) middle group's first parts with values
* `b654c65e7` feat(formal): rv64mc verify_bus_balance (48) head group's first parts with values
* `478cf878e` docs(formal): rv64mc verify_bus_balance (48) functional proof's progress in the ledger

Paths are relative to `formal/rv64mc/`. Logs are in this directory. I wrote `BusBalW/Run`, `FDefs`, `Pro` (stage 1), the agents' brief (`BRIEF-agents.md`, here) and the ledger notes. Seven sub-agents re-ran `BusBalT`'s parts against `FDefs`, at most four at once: HEAD then HEAD2 (`BusBalW/Head/*`), MID then MID2 (`BusBalW/Tail/*`, `BusBalW/Mid/*`), SIDE then SIDE2 (`BusBalW/Side/*`), BLOCK (`BusBalW/Block/*`). Each stopped at a part boundary for context; I built each group's modules (rc checked) and committed them. All have finished; no Lean process of theirs is left.

## D1. The mirror split: `Proof/Bus/BusBalW/Run`

* **What.** `headRust l : TM V1` (the depth's `require`, the grind, `samples 16`, `sample`, `verifyGkrRust`, the count root's checked test, `nextScalars 2`, two `nextScalar`s, returning `V1`: weights, `beta`, point, tree values, `memory`, `memory_final`, `bytecode_final`); `fromShare l bc v` (the share, its sumcheck, its value, the checked bytecode evaluation, then `TM.ofOption (fromFw …)`); `fromFw` (pure: the two `frameworkRust`s, `forms0`, `sidesRun` from side 0, `resultOf`); `sidesRun` (each side's `sideRust` over `SideP` records, `sidePs` the three sides' parameters as the code's `sides` array holds them: count side with no framework, weights `[1]`, `beta = 0`); `claimsOf`; `SideSel` (a side's selectors and `known`).
* **Claims.** `vbb_run`: `(verifyBusBalanceRust l bc).run t = ((headRust l).run t).bind fun r => (fromShare l bc r.1).run r.2`, proved by unfolding both sides to the same `do` block (`ofOption_bind`, `ofOption_some`, the totals list `[] ++ [a] ++ [b] ++ [c] = [a, b, c]`). `sideRust_sel`: under `SideSel`, `sideRust = some (fold.1, tv[k] + known + onesPadding + fold.2)`; `sideRust_none`: without any `SideSel`, `none`.
* **Why.** The functional proof carries the whole run `a.G` as the rest of the run from the current state, as `TableSumcheckW.Run` does; these are the rests at the groups' joins.

## D2. The joins and the groups: `Proof/Bus/BusBalW/FDefs`

* **Joins** (each `BusBalT`'s invariant at the same pc, and beside it):
  * `E14F` (14): `TrF` at the entry's state.
  * `C2InvF` (266): `a.G = (fromShare a.l a.bc v).run tc`, `TrF tc`, `V1At` (weights `sp + 0x1c8`; `beta` `sp + 0x100`, `0xf8`, from `Sponge::sample`'s `x10`, `x11` at instructions 92, 94; point `sp + 0xf0`/`0xe8` and its buffer live; tree values `sp + 0xe0`/`0xa0`, stored at 113, 166; `memory` `sp + 0x1e0`; `memory_final` `sp + 0xc8`/`0xd0`, 139 to 140; `bytecode_final` `sp + 0xb8`/`0xc0`, 164 to 165), the claims `ClaimsV` at `sp + 0x1f8`, the `index_mle`s at `sp + 0x210..0x228` (258 to 265).
  * `LInvF k` (477): `LVals`: `a.G = (sidesRun … (drop k) k forms totals).map (resultOf …, tc)`, `TrF`, `totals.length = k`, `SVals` (point and tree values, each side's record at `sp + 0x2d8 + 80 j`: fingerprints, weights at `+ 48`/`+ 56`, `beta` at `+ 64`/`+ 72`, stored at 429 to 475; its bus layout's placements at `BLA top j` with their counts; the claims; the bytecode point at `sp + 0x240`), the forms at `sp + 0x298`, the totals at `sp + 0x280`.
  * `BLInvF` (674), `TlInvF` (794): `LVals` at the side's start `M1`, `SideSel`, the selectors at `t1`, `t2`, `known` at `sp + 0x10`/`0x18` (661 to 662), the fold of the first `j` (all) blocks: its forms at `sp + 0x298`, its sum in `x19`/`x18` (663 to 665, 777 to 778), or `known + sum` in `x22`/`x21` (782 to 785; with no block `dot`'s result kept from 654 to 655).
  * `OInvF` (843): `a.G = some (r, tc)`, `TrF tc`, `ResV` (`r`'s five parts in the frame).
  * `FInvF` (69): `FInv` and `VerifyBusBalance.Post`; `XInvF pc`: `XInv` and `a.G = none`.
* **Groups** (callee-free statements, as `BusBalT.FwT`): `HeadF` (14 to 266), `MidF` (266 to 477), `SideF` (477 to 843), `BLoopF` (674 to 794), `TailF` (843 to 69), `ErrF` (the ten error paths). `Common` bundles what each assumes: the abort's acceptance, the stack, `Windows`, `Ctx`, `PreA`, `x2`, the epilogue's continuation at `FInvF` and the error paths' at `XInvF`.
* **Why these cuts.** They are `BusBalT`'s own (`C2Inv`, `LInv`, `BLInv`/`TlInv` of `BLoopT`, `OInv`, `FInv`, `XInv`), so each group re-runs a disjoint set of `BusBalT`'s parts, and the four agents could work in parallel against fixed interfaces. From the bytecode's check on the mirror is pure, so the rest is an `Option` and the transcript is fixed.

## D3. Prologue, epilogue, composition: `Proof/Bus/BusBalW/Pro`

* `pro_okF`: `BusBalT.total`'s opening run (to instruction 14) with `TranscriptAt` carried by `TranscriptAt.frameF` (the prologue writes only its frame; `PreR` gives `InFrame` and `ProofSafe`).
* `fin_okF`: `BusBalT.fin_ok` with `VerifyBusBalance.Post` carried through the epilogue (loads only), sealed by `PLift` as `TableSumcheckW.ret_okF`.
* `total : HeadF → MidF → SideF → TailF → ErrF → FnTB`: `fnTB_of` (the precondition `PreB = PreT ∧ PreR ∧ BcBound` sealed as `PreAS`), `fin_okF`, `ErrF` at it, then the four groups in order.
* Axioms pinned on `pro_okF`, `fin_okF`, `total`: `[propext, Classical.choice, Quot.sound]`.
* Evidence: `timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Bus.BusBalW.Pro` rc=0, 5183 jobs (`bPro.log`); the only warnings are the existing module-system notes on `Proof/Field/Reverse.lean` and `ESumBlockT.lean`.

## D4. Proved groups: `ErrF`, `TailF` (`Proof/Bus/BusBalW/Tail`)

* `Tail.err_okF : ErrF`: `BusBalT.Fin`'s ten error paths, `a.G = none` carried from `XInvF` to `FInvF`; `Post` at `none` is the result's first word `-1` (`post_none`).
* `Tail.tail_okF : TailF`: `BusBalT.ok_ok` with `Post` at `some r`: `BusResultAt` of `ResV`'s five vectors copied (`res_at`), the tag the claims' capacity (below `2^63`, so not `-1`), the transcript kept (`tr_ok`: `Ctx.apST`, `apSP`, `ProofSafe`).
* Evidence: `lake build Rv64mc.Proof.Bus.BusBalW.Tail.Err Rv64mc.Proof.Bus.BusBalW.Tail.Tail` rc=0, 5189 jobs (`bTail.log`). Axioms pinned. No heartbeat raise.
* Two-sided: both cases of the mirror pin the tag.

## D5. Findings against my joins, and the corrected joins

Each is a join too weak for its consumer, not a statement false of the binary; `FDefs` stays as committed (no statement changes after commit), the corrected joins live beside it, and `Pro.total` must be re-stated over them when the groups close (see Not done).

1. **`C2InvF` lacks the bus layouts' values** (HEAD, MID). `SVals` at 477 needs each side's placements (`PlW`) and counts at `BLA top j`, which only `bus_layout`'s post (instructions 30, 39, 48) gives. Corrected: `Mid/Defs.C2InvFB` (`C2InvF` and, per side, `BLV` and `LiveE`); `Head/B3.HeadFB` targets it (`b3_fb`), `Mid/Defs.MidFB` starts from it.
2. **`LInvF`/`BLInvF`/`TlInvF` keep the side's values only at its start `M1`** (SIDE). Nothing places the point, weights, placements or bytecode point apart from the forms' pieces that `add_scaled` writes, and the totals at the current memory are stated nowhere. Corrected: `Side/Defs.VLow`, `VLowP`, `LInvG`, `BLInvG`, `TlInvG` (each with `.toF`), statements `HeadG`, `TailG`, `BLoopG`, `SideG`, and `side_okG : HeadG → TailG → BLoopG → SideG`.
3. **The block loop needs three more facts** (BLOCK, confirmed by SIDE2): the forms' intra-form separation and index bound (`Block.FormsSep`, for `add_scaled`'s `SelfV`; an index of `2^64` aliases a smaller word, as 54's D3), the block count equal to the zip's length (`BLInv` only bounds it; the code's `min` at 656 to 659, `Side/HeadAlg.zip_len`), the selector tables apart from every piece. Corrected: `Block/Defs.BLInvG`, `TlInvG`, `BLoopG` (namespace `Block`). `FormsSep` is not derivable from `LInvG` for `k ≥ 1` (SIDE2), so `LInvG` must add it; it holds trivially of `forms0` at 477.
4. **The GKR's depth is reloaded from `sp + 0x150`** (HEAD2, instructions 93 and 96): the join at 52 carries that word (`Head/BlG.AFB`).
5. **Model lemma owed**: no lemma said `verifyGkrRust` keeps `t.proof`; `Head/KP.kp_verifyGkr` (and the transcript steps) now does.

Open notes, not yet checked in Lean: SIDE2's placements' `variableCount < 2^64` (follows from `LayoutAt`'s `logMemory_lt`, `logBytecode_lt` and `BusBlockAt`'s `logRows < 2^64`) and `blocks.length = RW top k 32 M1` (from `LInv`'s `SideOk` and `LayoutAt`'s `BlocksAt`).

## D6. Parts proved inside the open groups

* Head: `Head.bl_okG` (14 to 52, the three `bus_layout`s over `BusLayoutW.SpecF`, selected by return address through `holdsT_sel`, the depth's `require` to `XInvF 130`), `Head.gk_okG` (52 to 100: grinding bits, `grind_check` (Err to `XInvF 122`), `samples`, `sample`, `GkrW.FnT`); `Head/Run.g_eq` and continuations `r1` to `r7`. Build `lake build Rv64mc.Proof.Bus.BusBalW.Head.{Bl,BlG,B3,Gk}` rc=0, 5309 jobs (`bHead.log`).
* Mid: `Mid.midV_of`, `Mid.bs1_okF` (266 to 298: `next_scalar`, `sumcheck`; static `[None; 4]` as `EqStatic`), `Mid.bs2a_okF` (298 to 318: the value, `concat` into the bytecode point). Build rc=0, 5299 jobs (`bMid.log`).
* Side: `Side.tail_okG : TailG` (794 to 954 or 1686, re-running `SideE1` to `SideE6`, `SideESum`; `E::sum` through the new `SumAnyFT`, `Side.sumAnyF`, for empty iterators of any pointer); `Alg.total_limbs` (the code's xors are the mirror's total), `TV.tv_next`, `tv_last`; `FormsK.formsV_congr`; `HeadAlg` (`eqAbove_sel`: the mirror's `eq_above` never fails; `dot_none`: unequal lengths give no `SideSel` and the code aborts at `dot`), `HeadKeep.keepG`. Builds rc=0, 5233 and 5193 jobs (`bSide.log`, `bSide2.log`).
* Block: `Block/Model.blockForm_monoOk` (a block form's monomials are its coordinates'), `fold_succ`; parts `b1_0g` to `b1_3bg`, `il_loopG` (674 to 727, the block form built with `add_scaled` over `AddScaledFreshT` and `AddScaledF` combined, `addG`), `Forms740.formsV_740`, `P5.vb_740`. Build rc=0, 5293 jobs (`bBlock.log`).
* Every interface theorem pins `[propext, Classical.choice, Quot.sound]` (or fewer). `grep` for `sorry|admit|native_decide|bv_decide|implemented_by|^axiom` over the new files: nothing; no line over 120 characters, no dashes (Python check).
* Heartbeats: one raise, `Mid.bs1_okF` at 420000, measured `Used 281473` by `#count_heartbeats in` on a scratch copy (`mid2/HbBs1.lean`, `timeout 1900 campaign/scripts/lean-check.sh <copy> 1800`). One linter option: `Head.gk_okG` sets `linter.constructorNameAsVariable false` (reason comment: the linter times out in `whnf` on the executor's states; no proof depends on it).

## New contracts' `Pre`/`Post`

* `FnTB`'s `Pre` (`PreT ∧ PreR ∧ BcBound`): `walk`'s step 133 (`notes/walk-obligations.md`); `BcBound.1` serves 161's `EvalData.len` at site 344, `IdxBound` serves `Form::evaluate`'s and `add_scaled`'s index bounds in the block loop (`Block/Model.blockForm_monoOk`).
* `FnTB`'s `Post` (the match on `verifyBusBalanceRust`): `walk` binds the result and transcript.
* `SumAnyFT` (new second contract of 34): its `Pre` is `SumPreAny`, met at the side tail's site 811 (`TailA`); its value is used for the total.

## One-directional posts

None in the new contracts. `EqAbove.Post` (101's, one-directional) is used by SIDE2's plan only where `eqAbove_sel` shows the mirror never fails. `Samples.spec` is made total by `samples_some`.

## Not done

* **`FnTB` itself and the `Table` theorem.** Open parts: head 100 to 266 (Sc, Cl1, Cl2a to Cl2e, then `HeadFB`), middle 318 to 477 (Bs2b with `Bytecode::evaluate`'s `EvalData`, Fw1 to Fw3, then `MidFB` ending at `LInvG 0` with `FormsSep`), side body 477 to 674 (`HeadG`: the `eq_above` loops, the xor loop, `dot`, the setup), block loop 727 to 794 (`b1_4g` (740), `b1_5ag` (`padding_weight`, `mul`), `b1_5bg` (`Form::evaluate`, the sum), the loop), then `Pro.total` restated over the corrected joins (`C2InvFB`, `LInvG ∧ FormsSep`, `Block.BLInvG`/`TlInvG` reconciled with `Side`'s) and `Table/BusP8P6g`. Reason: size (13k lines of T proof re-run) and context: each agent stopped at a part boundary.
* The corrected joins exist in three namespaces (`Mid`, `Side`, `Block`); the next batch should fold them into one definitions file before the remaining parts, so the parts meet exactly.

## Where to look hardest

* `FDefs`' joins against D5: which conjuncts are now known insufficient, and whether `Side.LInvG` plus `Block.FormsSep` plus `Block.BLInvG` together suffice.
* `Run.vbb_run` and `sideRust_sel`: the mirror split the whole proof rests on.
* `Pro.fin_okF`: the epilogue's goal order (code equality first) and `Post` carried by `PLift`.
* `Tail.tail_okF`'s tag argument (the claims' capacity below `2^63`).
* `Side.Alg.total_limbs` against instructions 828 to 837 (the xor order and `^ 1`).


# Batch 8: `verify_bus_balance` (48) finished

Worktree `/home/devops/leanEthereum/leanVM-t11`, branch `formal/rv64mc-partial-p6g`. Base `478cf878e`. Head `329663c0a`. Diff `478cf878e..329663c0a`. Commits:

* `86c0eed02` Merge branch `formal/rv64mc-safety` (plain merge; one conflict, `README.md`'s `Proof/` bullet, resolved by keeping both sides' sentences).
* `329663c0a` feat(formal): rv64mc verify_bus_balance (48) computes the mirror's verify_bus_balance (FnTB, Table/BusP8P6g). This is one squashed commit; the run's logs are in `runW8p6h/`.

I wrote `Joins`, `Total`, the tail's `WLive`/`Static` threading (`Side/TV`, `TailA`, `TailB`, `TailC`), `Block/P10`'s `BExt`/`TExt`/`VBT` adaptations and the `FDefs` cleanup. Eleven sub-agents did the rest, at most four at once:

* HEAD, then HEAD2: `Head/`.
* MID, then MID2: `Mid/`.
* SIDE, then SIDE2: `Side/`.
* BLOCK, then BLOCK2: `Block/`.
* FVL: `Proof/Layout/FromElemVecFormL`, `Table/LayoutP8P6g`.
* GKRL: `Proof/Bus/GkrL*`, `Table/BusP8P6g2`.
* TABLE: `Table/BusP8P6g`, the ledgers.

Each agent's brief is `runW8p6h/BRIEF.md` plus its prompt. Every join change was logged in `runW8p6h/JOINS-CHANGES.md`. All agents have finished, and no Lean process of theirs is left.

## E1. One definitions file: `Proof/Bus/BusBalW/Joins`

* **What.** The fixed joins are moved, keeping their namespaces, from `Mid/Defs` (`lays`, `LiveE`, `BLV`, `C2InvFB`), `Side/Defs` (`VLow`, `VLowP`) and `Block/Defs` (`Fix`, `FixOk`, `DataAt`, `FHd`, `FormsSep`, `VB`). `Head/B3`'s `HeadFB` moves too.
  * The unified joins: `LInvH`, `BLInvH`, `TlInvH`. They have one existential set; the side's values are one `Block.Fix` record.
  * The statements: `MidH`, `SHeadH`, `BLoopH`, `STailH`, `SideH`, `side_okH`.
  * `Side/Defs.lean` and `Block/Defs.lean` are deleted, as nothing used their superseded joins. `FDefs` loses `LInvF`, `BLInvF`, `TlInvF`, `HeadF`, `MidF`, `SideF` and `BLoopF`.
  * `Pro.total` is restated in place as `HeadFB → MidH → SideH → TailF → ErrF → FnTB`. Neither `Pro.total` nor `FDefs` is merged.
* **Why.** The batch 7 parts must meet exactly. The `LExt`/`BExt`/`TExt` placeholders (`True ∧ …`, appended to only) let agents strengthen a join without breaking the others' destructuring.
* **Corrections this batch found** (all derived facts of the binary; none weakens what the run proves):
  1. `Block.DataAt` asked `Live` of the count side's weights `[ONE]`. These are static, at `0xa0000300`, above `heapEnd = 0x78000000` (SIDE). `DataAt` now asks `Live ∨ heapEnd ≤ q`.
  2. `Side.VLow` quantified over memories that may differ on static data, so `SVals` (side 2's weights) failed (MID). `VLow` now also assumes `env.Static X`, and every executor state has it (`BaseM`'s `MemOk`).
  3. `BExt` gains `Block.SB` (BLOCK): static words of `VB`'s buffers lie below the stack and are not `NEXT`'s word, so a call keeps them through `Env.Frame`.
  4. `WLive` (SIDE2): each side's weights are live, or static below `staticHi`. `LExt` holds it at the current memory, `BExt` and `TExt` at `M1`, and the tail carries it to `k + 1` (`Side.wLive_keep`).
  5. `TlInvH` uses `Block.VBT`, which is `VB` without `known`'s two frame words (SIDE2). A side with no block jumps 649 to 794 without the stores at 661 to 673. The tail reads `known + sum` from `x22`/`x21`.
* **Evidence.** The final build of all 95 new or changed modules, every file under `BusBalW` and `GkrL` plus the new `Table`/`Layout` files:

  ```
  timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build <95 modules>
  ```

  It gives rc=0, "Build completed successfully (7238 jobs)" (`runW8p6h/bFinal.log`). There are no warnings but the existing module-system notes on `Reverse.lean` and `ESumBlockT.lean`.

## E2. The groups, proved

| Group | Theorem | Instructions |
| --- | --- | --- |
| Head | `Head.head_okFB : HeadFB` | 14 to 266 |
| Middle | `Mid.mid_okH : MidH` | 266 to 477 |
| Side body | `Side.shead_okH : SHeadH` | 477 to 674/794 |
| Block loop | `Block.bloop_okH : BLoopH` | 674 to 794 |
| Tail | `Side.stail_okH : STailH` | 794 to 477/843 |

* **Head.** It chains `bl_okG`, `gk_okG`, `sc_okF` (100 to 164), `cl1_okF` (164 to 182) and `cl2_okF` (182 to 266, `C2a` to `C2e`).
  * The GKR's join `GF` gains the result tag `≠ -1` and the point `Live`.
  * Claims pushed in place (197 to 218, 234 to 253) break the `HB`-style keeps. The fix carries apartness from the claims' buffer (`Head/Ap`: `VAp`, `CV`) and rebuilds the transcript from the entry's (`tr_base`).
* **Middle.** It chains `bs1_okF`, `bs2a_okF`, `bs2b_okF` (318 to 364), `fw1_okF`, `fw2_okF` and `fw3_okF`.
  * `bs2b_okF` uses `Bytecode::evaluate`'s `EvalData`, discharged in Lean: `pre` by the ghost bytecode `Mid/BcGhost` and the owned header; `len` by `BcBound.1`.
  * At 477, `VLowP`'s `W` is `NEXT` at the forms' allocation (`Mid/VLow.vlow_of`). `FormsSep` of `forms0` holds vacuously.
* **Side body.** Batch 7's `T1` to `T3` loops and `sd_ok` are re-run with values (`Side/V0` to `V8`), with `dot` through `DotLenT.specT`.
  * When the lengths differ, `dot` aborts, an accepted `AbortStop`.
  * `blocks_len` gives `RW top k 32 = blocks.length`, and `H0.sidePs_vc` the placements' `variableCount < 2^64`. These are batch 7's two open notes.
* **Block loop.** It adds `b1_4g`, `b1_5ag` and `b1_5bg` (P6 to P8), then `Total.loop` over one block (`P10.block_okH`). `VLowP` and the totals are moved by `KO`/`KC` and `VLow.mono`. The loop has no `Err` path: the code's aborts are accepted stops.
* **Tail.** Batch 7's tail is ported to `TlInvH` and `LInvH (k + 1)` (`FormsSep` by `Block.formsSep_congr`, `PWLow`, `WLive`).
* **Composition.** `Total.totalF : FnTB` is `Pro.total` over the five groups, with `side_okH`, `Tail.tail_okF` and `Tail.err_okF`.
* Axioms are pinned at `[propext, Classical.choice, Quot.sound]` (or fewer) on every group theorem, every part's interface theorem and `totalF`.

## E3. Two stronger callee contracts, proved

* **`Head.GkrL`** (152's third contract): `GkrW`'s functional post, plus the returned point's buffer `Live`, also when empty.
  * Why: `C2InvF`'s `PtV` and the spec's `BusResultAt.point` ask it. The point is empty only at depth 0, which contrived layouts whose stacking total wraps reach. There `FreshVecE`'s `cap = 0` says nothing of the pointer.
  * Proof: `Proof/Bus/GkrL.total`. It is `GkrW.total` with one split: an empty point means depth 0 (`GkrL/Model.depth_zero`), and that path stores `Vec::new()`'s pointer `8 ≤ NEXT` (`Windows.next_ge`). Otherwise `livePt_of_post` applies.
  * Image: `Table/BusP8P6g2.verifyGkrL`, with `BusP8P6eG.verifyGkrF`'s hypotheses.
* **`Mid.FvL`** (160's third contract, `Proof/Layout/FromElemVecFormL.SpecL`): `FromElemVecFormFreshT.PostT`, plus every copy as long as the argument (`CopyLen`), plus the result's buffer `Live`.
  * Why: `LVals` needs the forms to be exactly `forms0`.
  * Proof: the `Fresh` loop with `FromElemVecFormBL`'s `LenV` and no heap budget. When `n = 0` the pointer is `8`.
  * Image: `Table/LayoutP8P6g.fromElemVecFormL`.

## E4. At the image: `Table/BusP8P6g`

* `verifyBusBalanceF : BusBalW.FnTB env (liftProg fns) Idx…VerifyBusBalance Needs…` and `verifyBusBalanceW` (by `ofTB`). Both have axioms pinned.
* Hypotheses: `hnext`, `hend`, `hk`, `hc`; the data words `hdiv`, `hfe`, `hfv`, `hfd`; and three new ones:
  * `hz`: the sumcheck's `&[None; 4]` words.
  * `hw`: `[ONE]`'s words.
  * `hhi : env.staticHi = env.nextAddr`. This is `rfl` at `Final/End.lean`'s `env`.
* Where each of `totalF`'s hypotheses is discharged: TABLE's report, recorded in `notes/status.md` row 48.
* Ledgers:
  * `notes/status.md`: row 48 to class A, row 160 to A, and row 152's third contract.
  * `README.md`: the `Proof/` bullet and the `Table/` list.
  * `notes/walk-obligations.md`: 48 at step 133 through `verifyBusBalanceF`, owing `BcBound`.

## Heartbeats

| Declaration | Limit | Measured use |
| --- | --- | --- |
| `Side.t1l_loopV` | 370000 | 248193 |
| `Side.t2l_loopV` | 390000 | 260670 |
| `Side.sdV` | 420000 | 282105 |

* Each use was measured by `#count_heartbeats in` on scratch copies `runW8p6h/side2/Hb{H1,V3,V6}.lean`, with `timeout 1900 campaign/scripts/lean-check.sh <copy> 1800`.
* Each raise has a reason comment.
* Batch 7's `Mid.bs1_okF` (420000) is unchanged.

## New contracts' `Pre`/`Post`

* `FnTB`: as batch 7 (D3). `walk` owes `PreB` at step 133.
* `GkrL`:
  * `Pre`: `GkrW.PreF`, met at 48's call site 96 as `GkrW.FnT`'s.
  * `Post`'s `LivePt`: used by `Head.gk_okG`, then `PtV` and `ResV`.
* `FvL`:
  * `Pre`: `FromElemVecFormT.PreT`, met at site 427 as `BusBalT.fw2`'s.
  * `CopyLen`: used by `Mid.fw3_okF` for `forms0`.
  * `Live`: used by `LiveVecAt` of the forms.

## One-directional posts

None. Every group post is the two-sided match (equalities with `sideStepRust`, `fromFw` and the others). The error paths pin `a.G = none`.

## Not done

* Nothing of the task's list. 48's functional contract is proved at the image.
* Not addressed:
  * `walk` must still discharge `BcBound` (`notes/walk-obligations.md`).
  * `hhi` is a new environment hypothesis of the Table theorem; the final theorems must supply it (`rfl` at `Final/End`'s `env`).

## Where to look hardest

* `Joins`' final shape against its consumers: `LExt`/`BExt`/`TExt`'s contents, `VBT` at 794, `VLow`'s `Static` assumption.
* `Mid/BcGhost`: `EvalData.pre` through a ghost bytecode whose digest is the memory's.
* `GkrL/Model.depth_zero` and the depth-0 path's pointer `8`.
* `Head/Ap.tr_base`: the transcript rebuilt from the entry across the claims' in-place stores.
* `Table/BusP8P6g.wStatic`, which needs `hhi`.

## Coordinator note (review R1 of batches 7 and 8)

Clean; squash-merged. Fixed at merge: the "not proved" wording in `BusBalW/Defs` and the README; row 34 names `Side.SumAnyFT`. `vbb_run` is closed by `simp`, not `rfl`. Where the Rust indexes and would panic, the Model uses `take`/`getD`/`modify`: sound under `AbortStop`, and the no-abort track (`BusBalB`) shows those indices in range.

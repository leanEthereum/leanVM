# Defence: wave 8, track P2m (Keccak GKR), batch 5

Worktree `/home/devops/leanEthereum/leanVM-t10`, branch `formal/rv64mc-partial-p2m`. Base `4d996d8c1`. Head `d7ae0419d`. Paths below are relative to `formal/rv64mc/`; logs are in this directory (`runW8p2m/`).

Commits (oldest first):

* `d7ae0419d` feat(formal): rv64mc verify_layer's grind to the second sumcheck with values (VerifyLayerW/PartsB1, PartsB2) (item 1, row 138)

## Claims common to the batch

* **No existing Lean file changed.** `git diff 4d996d8c1 --name-status` prints `M README.md`, `M notes/status.md` and three added files: `Proof/Keccak/VerifyLayerW/RunB.lean`, `PartsB1.lean`, `PartsB2.lean`. No trusted statement, spec, contract or proof changed; no `Core/` or `Tactic/` file touched.
* **No forbidden constructs, no leftovers.** `grep -n "sorry\|admit\|native_decide\|bv_decide\|implemented_by\|^axiom\|trace_state\|count_heartbeats"` over the three files prints nothing.
* **Style.** A Python scan finds no line over 120 characters and no U+2013/U+2014 in the three files; each has a module docstring.
* **Raised heartbeats**: one. `PartsB1.p314W` `maxHeartbeats 740000` with a reason comment; measured by a copy with `#count_heartbeats in` in place of the option (`HB_PartsB1.lean`, log `hb1.log`): `Used 488958 heartbeats` (1.51x). `p404W` was measured the same way (`HB_PartsB2.lean`, `hb2.log`): `Used 98434 heartbeats`, so it runs under the default and carries no option. Every other declaration compiles under the default.
* **Axiom pins** by `#guard_msgs in #print axioms`: `[propext, Classical.choice, Quot.sound]` on `e328W`, `p306W`, `p314W`, `p336W`, `p344W`, `p356W`, `p368W`, `p386W`, `p392W`, `p404W`, `e560W`, `partsBW`; `[propext, Quot.sound]` on `muW_keep`, `muW_words`, `slot_sc`.
* **Evidence, last build after the final edit**, from `formal/rv64mc`: `timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Keccak.VerifyLayerW.PartsB2 > b3.log; echo rc=$?` gives `rc=0`, `Build completed successfully (5071 jobs).`; `grep -v Reverse b3.log | grep -i "error\|warning"` prints nothing (the lakefile sets `warningAsError`). `PartsB2` imports `PartsB1`, which imports `RunB`.

## D1. The model cut after the grind (`RunB`)

* **What.** `afterSc1 claim mu kappa point value` (the text of `afterCheck` from the second `sumcheck` on, with `mu`, `kappa` and the first `sumcheck`'s result as parameters), `afterSample claim product s` (the first `sumcheck` over `polyEvalRust product s` and `claim.point.map some`, then `afterSc1` at `instanceWeightsRust s` and its sum), `afterGrind` (the sample, then `afterSample`). `afterCheck_eq` and `afterSample_eq` are `rfl`, so the pieces are the model's own text. Run lemmas: `run_gc_none`, `run_gc_some` (`grind_check(grindingBitsRust 46)` fails or succeeds), `run_sample` (`rfl`: the challenge is `t.sponge.sample.1`, the next state `{t with sponge := t.sponge.sample.2}`, `TM.sample`), `run_sc1_none`, `run_sc1_some`.
* **`MuW`** (`LiveVecAt` of `E`s at a frame word) and `muW_keep` (header kept, buffer below `NEXT` kept, `NEXT` not lower).
* **Why.** Each part carries `Rest … k tk` with `k` the model's continuation from the current point; the cuts are exactly where a callee's run lemma applies.

## D2. The parts with values (`PartsB1`, `PartsB2`)

`VerifyLayerT.PartsB`'s cuts are kept (306, 314, 328, 336, 344, 356, 368, 386, 392, 404, 430, 560), each T state the first conjunct of the W one; the values ride as `V306` … `V430`.

* `e328W`, `e560W`: `e328`, `e560` with `VerifyLayer.Post`'s `none` branch (`tag_keep` as `e148W`).
* `p306W`: `grinding_bits(46)` by `GrindingBitsT.specT` (it states the count): `a0 = ofNat (grindingBitsRust (0#64 ++ 46#64))`.
* `p314W`: `grind_check` through `GcF` (`gcW`, sealed): its `Pre` from `hrest.2` (`TranscriptAt` at `t1`), `InFrame sp` (`sp < top ≤ a1`, `OwnedT`'s bound), `ProofSafe` from `OwnedT` lowered to `sp` (`proofSafe_sp`), the bits `< 2^32` (`bits_lt`); its argument is `grindingBitsRust (ofNat 128 46)` by `bits_word`. The `Ok` tag branch: `GrindCheck.Post`'s `some` arm, the rest `afterGrind` from `t2` (`run_gc_some`), the product kept (`prv_keep`: frame words read by `base_call`'s `rd`, the sponge and stream offset of the transcript lie at or above `top`, `tr_out_ge`, `frame_not_tr`; the heap by `heap_call`). The `Err` branch: `run_gc_none`, so `(VL regs c).run t = none`, to `e328W`. The two cross cases are refuted by the tag (`Ok.tag = -1` against `hc`).
* `p336W`: `Sponge::sample` through `SmF` (`smW`), `Pre` by `SumcheckW.sm_pre`; the transcript after it by `TranscriptAt.through` (the sponge from `Sample.Post`, every word outside the sponge's 328 bytes kept below `NEXT` and from `top` on); the rest `afterSample pr s` by `run_sample`; `s` in `s5` and `a1`.
* `p344W`: `instance_weights(s)` through `InstanceWeightsW.FnT` (`iwW`, sealed). `Pre`: `a1`, `a2` the limbs of `s` (carried), the slot `sp + 0x40` owned and `sp` aligned (closed by `rv_closeT`). `Post`'s `VecAt` and `Fresh` give `MuW` at `top - 656` (fresh implies live in the new memory). The transcript by `tr_call` (the slot lies in the frame), the product by `prv_keep` (its words `top - 672`, `top - 664` are outside the slot `[top - 656, top - 632)`).
* `p356W`: `kappa = E::sum(mu)` through `ESumCopiedSafeT.SafeT` and `ESumCopied.spec` combined by `of_holds_out` (as `Check.p266W`); its `Pre`: `mu`'s pointer and length from `MuW` (`muW_words`), the end `ptr + len <<< 4 = ptr + ofNat (16 len)` (`shl4`); value `limbs (sumRust mu)` by `limbs_sumRust`.
* `p368W`: `poly_eval(product, s)` through `SumcheckW.peW`: `OwnSlice` from `ProdV` (`own_vec`), `PeS` from `PrV` and `s`; value `limbs (polyEvalRust pr s)`; `kappa` moved to `s3`, `s4`.
* `p386W`: no call; the value moved to `s5`, `s6`, the point's length read.
* `p392W`: `from_iter` through `FromIterOptW.FnT` (`foW`, sealed): `PointSome.Pre`'s slice from the claim at the current memory (`claimAt_keep`: pointer `+32`, length `+40`, elements, live), `x12 = ptr + 16 len` without wrap (live below `NEXT`), `Owned` by liveness; the slot `sp + 0x58` owned by `rv_closeT`. `Post`'s `NewVecOptE` gives `EqW` (fresh implies live unless empty).
* `p404W`: `sumcheck(value, 3, &equalities)` through `SumcheckW.FnT` (`scW`, sealed). `Sumcheck.PreS`: `TranscriptAt` at `t3` (carried); `SlotArgs` for the slot `sp + 0xa0` (`slot_sc`: the slot `[top - 560, top - 520)` in the frame, apart from the transcript at or above `top` and from the proof, live below `NEXT` or at or above `top`); `a2`, `a3` the value's limbs (carried in `s5`, `s6`); `SliceArgs OptionsAt` from `EqW` (the no-wrap bound from liveness); `Live` by `EqW`'s second disjunct, which needs the point non-empty (D3). After it: the `Err` tag branch with `run = none` to `e560W` (`run_sc1_none`); the `Ok` branch with `FreshVecE` of the point (its header in `s10`, `s2`, `s1` as `PtW`, `HdrV` from the T post), the value at `sp + 0xb8`, `sp + 0xc0` (`EAt` at the slot's `+24`), the transcript at `t4`, the rest `afterSc1` (`run_sc1_some`); the two cross cases refuted (a capacity `< 2^63` is not the tag `-1`; an `Err` tag is `-1`).
* `partsBW`: the parts composed, from `G1 ∧ V306` at 306 (what `Check.p294W` and `Head.p58W` deliver: `G1`, the rest `afterCheck pr`, `PrV`) to `G3 ∧ V430` at 430.

### Pre at the callee sites inside `partsBW` (which fact discharges each conjunct)

* `grind_check` (157 to 161): `TranscriptAt` from `V306`'s `Rest`; `InFrame`, `ProofSafe` from `Ctx.tO`/`BaseM`'s `OwnedT`; bits bound by `bits_lt`.
* `sample` (168 to 170): `SpongeAt`, `InFrame` from the transcript (`sm_pre`).
* `instance_weights` (172 to 177): limbs of `s` from `V344`; slot owned, `sp` aligned by the executor.
* `E::sum` (178 to 183): `PreS` from `MuV` (`sum_vec`), `ESumCopied.Pre` from `MuW`.
* `poly_eval` (184 to 192): `OwnSlice` from `ProdV`; slice from `PrV`; point from `V356`.
* `from_iter` (196 to 201): from `ClaimAt` at the entry (`claimAt_keep`).
* `sumcheck` (202 to 210): as listed under `p404W`; `Live` needs `hne`.

### Post users

`partsBW`'s `V430` (the rest `afterSc1`, `mu` at `sp + 0x40`, `kappa` in `s3`, `s4`, the point in `s10`, `s2`, `s1`, the value at `sp + 0xb8`) is the input `PartsC`'s second `sumcheck` (`p430`) needs: the value is its claim (loaded from `sp + 0xb8`, `sp + 0xc0` at instructions 216, 217), `kappa` the layer check's, `mu` and the point the result's.

## D3. Finding: `Sumcheck.PreS` is not dischargeable at `verify_layer` 210 for an empty point

* **What.** `Sumcheck.PreS` asks `Live m (regs .x15) (24 |eqs|) ∨ InStatic …` even when `eqs = []`. At 210 the slice is `from_iter`'s result over `claim.point.map some`; for an empty point `PointSome.Post`'s `NewVecOptE` says only `xs.length = 0 ∨ Fresh`, so nothing places the (dangling) pointer below `NEXT`, and `Env` has no lower bound on `NEXT`. The review of P3m (Q3, "Live also holds for an empty vector") is not derivable from P2j's post.
* **What I did.** `p404W` (and so `partsBW`) takes `hne : c.point ≠ []`. No statement was changed.
* **How the total can close it.** Either a corrected `sumcheck` contract admitting an empty slice with any pointer (`eqs = [] ∨ Live ∨ InStatic`; its proof reads no element when `eqs = []`), or a corrected `verify_layer` contract with `c.point ≠ []` beside `Check.FnTS`. The second holds at `verify_keccak`'s call sites (263, 300): its claims are `KeccakSized`, point length `logSteps - 4 + 1 ≥ 1` (argued from `Model.SimR.keccakLayers`, not checked in Lean).

## Not done

* **`PartsC`, `PartsD`, `total` and its `Table` theorem** (item 1's rest): not started; the budget went to `PartsB`. `PartsC` (T: 1054 lines; the second `sumcheck` over the static `&[None; 11]`, whose `OptionsAt` in `.rodata` at 224 is the data fact the brief names, `next_scalars(3)`, `eq_z`, `eq_lane`, the layer check) and `PartsD` (T: 975 lines; the second grind, the sample, `try_from_fn`, `from_iter`, `linear_transpose`, the result) remain. `V430` is the interface `PartsC` starts from. The `.rodata` `OptionsAt` fact at 224, 288 and 450 is neither discharged nor stated yet.
* **`open` (139) and `verify_keccak` (60)**: not started (they need `verify_layer`'s contract).
* **D3's corrected contract** is described, not written.

## Where to look hardest

* `RunB.afterSc1`/`afterSample`: that they are verbatim `afterCheck` (the `rfl` of `afterCheck_eq` and `afterSample_eq` checks it).
* `PartsB1.p314W`: the bits' argument (`bits_word 46#64`), and that each branch refutes the other outcome of `GrindCheck.Post`.
* `PartsB1.p336W`: `TranscriptAt.through`'s `hk` (frame words outside the sponge kept).
* `PartsB2.p404W`: `slot_sc` (the slot apart from the proof in both `ProofSafe` cases); the cross-case refutations; `PtW`'s capacity from `FreshVecE` (`cap = 0 ∨ Live`).
* D3: that the empty-point case really cannot be discharged from the existing contracts.

# P2n: `verify_layer` 138 finished functionally

Base `d7ae0419d`. Head `53d6e158b`. Commits (oldest first):

* `c704a28cc` feat(formal): rv64mc verify_layer's second sumcheck to the second grind with values (VerifyLayerW/RunC, PartsC1 to PartsC4)
* `53d6e158b` feat(formal): rv64mc verify_layer computes the mirror's verify_layer (VerifyLayerW/PartsD1 to PartsD3, Total, Table/KeccakP8P2n)

Logs are in `scratchpad/runW8p2n/`. `PartsD1` to `PartsD3` were written by a forked worker under the same rules and interface (`V696`, `RetKW` in `RunC`); I reviewed, renamed its `ptW_keep` to `ptW_keepH` (clash), and composed.

## Claims common to the stage

* **Existing files changed**: `RunB.lean` (adds `sumcheck_length`), `PartsB2.lean` (`V430` gains `point.length = c.point.length`, proved in `p404W` from `sumcheck_length`), both this track's unmerged files; `README.md`, `notes/status.md` (row 138). No trusted statement, spec or other track's file changed; no `Core/` or `Tactic/` file.
* **No forbidden constructs**: `grep -n "sorry\|admit\|native_decide\|bv_decide\|implemented_by\|^axiom\|trace_state\|count_heartbeats\|maxHeartbeats"` over `VerifyLayerW/*.lean` and `Table/KeccakP8P2n.lean` prints nothing. No heartbeat raise anywhere (the fork measured `p704W` at 83884 under the default; every other declaration compiles under the default).
* **Style**: a Python scan (characters, not bytes) finds no line over 120 and no U+2013/U+2014 in the new or touched Lean files; each has a module docstring. Long axiom pins use `#guard_msgs (whitespace := lax)` split after a comma.
* **Axiom pins** on every theorem of `RunC`, `PartsC1` to `PartsC4`, `PartsD1` to `PartsD3`, `Total` (`totalP`, `ofTP`) and `Table/KeccakP8P2n` (`verifyLayerF`, `verifyLayerW`: `[propext, Classical.choice, Quot.sound]`; `staticNones`: none; `rodataNones`: `[propext]`).
* **Evidence**: `timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.KeccakP8P2n > bE.log; echo rc=$?` gives `rc=0`, `Build completed successfully (6210 jobs).`; the only warnings are the pre-existing module-system notes of `Proof/Field/Reverse.lean` and `ESumBlockT.lean`. `KeccakP8P2n` imports `Total`, which imports `PartsC4` and `PartsD3`.

## E1. The model cut (`RunC`)

`afterSc2` (from `next_scalars(3)`), `afterT` (the checked layer check), `afterLocal` (second grind to the result); `afterSc1_eq`, `afterSc2_eq` by `rfl`, so the pieces are the model's text. `afterT_unchecked`, `afterT_checked` (given `atLocalRust = some a`: the run is `afterLocal`'s if `a * (kappa t0 + (kappa + t1) t2) = value`, else `none`). `atLocal_lacc`: for `1600` weights, `eq_z` of `64`, `eq_lane` of `32`, `atLocalRust = some a` and `ESumLaneW.lacc 64 _ _ _ 25 = some (limbs a)`. `optionsAt_nones`: `n` `None`s from `3 n` zero words of a `DataRef.Words` table.

## E2. Decisions

* **Corrected contract `FnTP`** (`VerifyLayerW/Total`): `Check.FnTS`'s precondition (`PreF` and `step < 2^63`) plus `c.point ≠ []` (coordinator's decision, D3) **and `c.weights.length = 1600`** (second finding, below). New definition beside `FnTS`; nothing existing changed. `specWP`/`ofTP`: the windowed partial form.
* **Finding 2: weights not a multiple of 64.** `ESumLaneW.PostF` is one-directional: `∀ s, lacc … = some s → result = s`. When the last chunk is short, `dot` panics in the binary and `lacc = none` in the model; the contract then says nothing on a return, so the layer check's operands are unknown and the `Ok` path cannot be related to the model's `none`. `FnTS` is therefore not provable from the existing callee contracts. `FnTP` asks `weights.length = 1600`, `verify_keccak`'s claims' shape (`Model.KeccakSized`: `weights.length = 1600 ∧ point.length = logSteps - 4 + 1`, so also `point ≠ []`), and the same as the no-abort contract's `ClaimOk` (`(m.getMem (c + 64)).toNat = 1600`, point length `log_steps - 3` with `4 ≤ log_steps`). Both call sites (263, 300) meet it by `KeccakSized` (argued from `Model.SimR.keccakLayers`, not checked in Lean; `verify_keccak` is not at this stage).
* **`.rodata` `None`s.** Site 224 (this function): `StaticNones env L` = `InStatic` of the slice (discharged at the image by `decide` after `hend`, `hnext`: `Table/KeccakP8P2n.staticNones`) and `DataRef.InData` of its `33` words, the named hypothesis `hz` of the `Table` theorems (every static-data table is an `InData` hypothesis at `Table` level, discharged in `Final/EnvFacts` style); the words are all zero by `decide` (`rodataNones`), and `optionsAt_nones` turns them into `OptionsAt`. Sites 288 (`verify_bus_balance`) and 450 (`verify_keccak`): `rodataNones` proves their `12` words zero; with their own `InData` and `InStatic` facts, `optionsAt_nones` (with `n = 4`) gives their `OptionsAt`. Not used by any proof yet (those functions are not at this stage).
* **Completeness rule (coordinator).** `VerifyLayer.Post` is two-sided: it matches on the run; on `none` the result's tag is `Err`, on `some` the result is `ClaimAt` of the model's claim (whose first word, `mu`'s capacity `< 2^63`, is not the `Err` niche). Every `Err` part (`e328W`, `e548W`, `e560W`, `e570W`, `e578W`, `e718W`, `e856W`, `e858W`) receives `(VL regs c).run t = none` from `Rest`; every `Ok` continuation carries `Rest`. One-directional callee posts used: `ESumLaneW.PostF` (see finding 2; at our site `lacc` is always `some`, `atLocal_lacc`).

## E3. Parts (`PartsC1` to `PartsC4`)

* `p430W`: second `sumcheck` through `SumcheckW.FnT` sealed in `sc2W` (`CallS2` adds the claim's limbs; `PreT` as `VerifyLayerT.sc_sealed`; `PreS`: `TranscriptAt` at `t4` from `V430`'s `Rest`, `slot_sc`, the value's limbs loaded from `sp + 0xb8`, `sp + 0xc0` (`V430`), `SliceArgs OptionsAt` by `optionsAt_nones`, `InStatic` from `StaticNones`). `Err`: `run_sc2_none` to `e570W`; `Ok`: `local` `FreshVecE` of length `11` (`sumcheck_length`), so live; rest `afterSc2` (`run_sc2_some`). Cross cases refuted as in `p404W`.
* `p460W`: three frame stores; `FK` (frame stores keep `NEXT`, the heap, the caller's frame and `K`'s words) gives the transcript, `mu`, the point, `local`.
* `p472W`: `next_scalars(3)` through its total and first contracts combined (as `p40W`); `Err` to `e578W` (`run_ns_none`); `Ok`: `t` fresh of length `3` (`Returns.nextScalars`), live. From here `VCore` bundles the rest, `mu`, `kappa`, the point, the second value at `sp + 0x18`, `sp + 0x10`, `t`.
* `p490W`, `p504W`: `eq_kernel(local[..6])`, `eq_kernel(local[6..])` through `EqKernelW.FnT` sealed in `ekW` (`PreR`: slot owned and in frame, `SliceArgs` by `EListAt.take`/`drop`, `Live` from `local`'s); results `64` and `32` elements (`eqk_length`), fresh hence live (`MuW`).
* `p514W`: the checked byte (`checked_byte`); unchecked: `afterT_unchecked`, straight to `V696`.
* `p524W`: with the weights' length word `1600` (from `ClaimAt` and `hwl`) and `eq_lane`'s `32`, the executor leaves two branches: `n = 25` and a refuted `32 ≤ 25`. `LaneOk`: `ESumLaneW.PreF 25 64 weights eq_z eq_lane` (`SumPreT` from T's `memZ`, the data read through `ZipM`, kept by `zipFK`).
* `p616W`: `E::sum` through `SumFnT` sealed in `slW`; value `limbs a` by `atLocal_lacc`.
* `p620W`, `p638W`: bounds checks (`Aborts`). `p622W`, `p650W`: `E::mul` (`EMul.Post`, `eMul_eq`, `eAdd_eq`), `t`'s words by `tv_at`. `p666W`: the product `a * ((t1 + kappa) t2 + kappa t0)` equals the model's by `sum_comm` (`ring`); a differing limb gives `run = none` (`afterT_checked`) to `e856W`/`e858W`; both equal give `eq_of_limbs` and `V696`.

## E4. `PartsD` (fork) and `totalP`

* `partsDW` (`PartsD3`): from `G6 ∧ V696` to the return, needing `hS` (result at or above `top`) and `hne` (the returned point nonempty, hence live for `ClaimAt`'s `LiveVecAt`, through `V430`'s new length fact). `afterBeta` is `@[irreducible]` with a reason comment (defeq checks otherwise evaluate `linear_transpose`'s length check over `1600` elements). `run_beta`: after the sample the run always succeeds.
* `totalP`: the T total's composition with the W parts; the entry's transcript carried across the prologue's thirteen saved-register stores by `FK` and `tr_keep`.

## Pre at the callee sites added in P2n (which fact discharges each conjunct)

* `sumcheck` (224): see `p430W`. `next_scalars` (240): `TranscriptAt` from `Rest`, `SlotArgs` by `slot_ns`. `eq_kernel` (251, 256): see `p490W`/`p504W`. `E::sum` over the chunks (308): `LaneOk`. `E::mul` (318, 332, 340): none. PartsD's: the fork's report, summarised in E4 (grind_check from `Rest`, `InFrame`, `ProofSafe`, `bits_lt`; sample `sm_pre`; `try_from_fn` `tf_pre` from `eq_lane`'s `MuW` and `beta`; `from_iter` `fi_pre`; `linear_transpose` `lt_pre`).

## Post users

* `V696` is `partsDW`'s input; `RetKW` (`ret_okW`) consumes `VerifyLayer.Post`. `FnTP`'s post is the Table theorem's; its caller `verify_keccak` (60) is the next user.

## Not done

* **`open` 139 and `verify_keccak` 60**: not started (budget went to `PartsC`, `PartsD`, `total`).
* `FnTS` itself is not proved (finding 2 and D3 make it unprovable from the existing callee contracts; `FnTP` replaces it). The `KeccakSized` facts at `verify_keccak`'s sites are argued, not checked.
* Sites 288 and 450: only the zero words and the general lemma; their `InData`/`InStatic` facts belong to those functions' `Table` theorems.

## Where to look hardest

* `RunC.afterT_checked` and `atLocal_lacc` (the chunk count `25`, the zip with `32` lanes).
* `PartsC3.p524W`: that the surviving branch is the code's `n = (1600 >> 6) + (1600 & 63 != 0) = 25` and the refuted one `32 ≤ 25`.
* `PartsC4.p666W`: operand order of the three `E::mul`s against the model's `atLocal * (kappa * t0 + (kappa + t1) * t2)`.
* Finding 2: that `ESumLaneW.PostF` really leaves a short last chunk's return unconstrained.
* `PartsD1.afterBeta` irreducibility and `run_beta` (the run never fails after the sample).

## Coordinator note (review R1 of P2m and P2n)

Clean. `FnTP` (adding `c.point ≠ []` and `c.weights.length = 1600`) is accepted as the contract. Corrections: `LinearTranspose.Post` (used in `PartsD3`, always `some` there by `lt_some`) is a second one-directional callee post; `PartsB1.p314W` has a heartbeat raise (P2m's, 488958 of 740000); about 24 helpers in `PartsD1` to `D3` are unpinned; `RunC`'s docstring cites a nonexistent `afterT_eq`. Owed: `vl_check` and the two 12-word `InData` checks belong in `Final/EnvFacts` when `verifyLayerW` reaches an end theorem.

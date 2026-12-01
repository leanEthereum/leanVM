# Defence: wave 8, track P7 (WHIR functional), batch 1

- Worktree `/home/devops/leanEthereum/leanVM-t8`, branch `formal/rv64mc-partial-p7`.
- Base `97bb20f34`. Head `89fe2fc64`. Diff `97bb20f34..89fe2fc64`.
- Commits: `7b34b4ea7` (item 1, `Defs`), `89fe2fc64` (item 3, the parts through the round loop).
- Paths are relative to `formal/rv64mc/`.

## Summary

Item 1 (the plan and the fixed definitions) is done: `Proof/Whir/VerifyWhirW/Defs.lean`. Item 2: no callee of 74 lacks a functional contract (D2); what is missing is a fact about `Err` payloads that no callee contract states (finding F1). Item 3: the parts from the entry through the round loop, written against `Defs` (D4, D5).

## D1. The plan: 74's functional contract on top of its no-abort proof

- **What.** `FnB` (`Defs`): `HoldsT env p i need (PreF …) (PostF …) VerifyWhirT.Out` with the default `Stop` (never stops), where
  - `PreF = VerifyWhirB.PreB ∧ StackedOpening.WhirPreAl ∧ BasisOk`,
  - `PostF = VerifyWhirT.PostT ∧ StackedOpening.WhirPost`.

  `WhirPost` is `StepPost` of `Model.verifyWhirRust`: a `match` on the run, `Ok` and `TranscriptAt` at the last state on `some`, `x10 ≠ Ok`'s niche on `none`. So the contract is two-sided. `specW` (`HoldsW`, `WhirPost`, `OutWhirR`) follows by `ofB` (`holds_stop_code`).
- **Why on top of B.** The functional proof needs every shape fact the no-abort proof established: `derive_config`'s folds in the heap (`XB`'s `FoldsAt`), the level's fold (`XL`), the lengths that kill the panics and make the pure mirrors return (`fold_row` on `2^F` lanes, `novel_eval`'s bound, `multilinear_eval`'s `2^mu`, the glued claims' `GOk`). Following `VerifyWhirB`'s cut points, invariants and proofs, adding the values, reuses all of them. The cost is that `PreF` includes `CtxB` (the heap budget `Fits vwBudget`): the functional contract is stronger than a T-based one would be in its precondition, and its callers (66, `walk`) discharge `CtxB` from their own B proofs, which they need for `MainSpecB` anyway. In exchange the contract says the run never aborts, which a completeness theorem wants.
- **`BasisOk`** (`∀ pt, pt.length = log_n → (basisRust cs scales pt).isSome`). `evaluate_basis` (88) has only a one-directional contract (`StackedOpening.BasisPost`, `∀ v, basisRust … = some v → …`). Where its mirror fails, nothing says the closure does not return a value; the code would then go on to `require(weight * residual == claim)`, which could pass, and 74 would return `Ok` where `Model.verifyWhirRust` is `none`. So 74's two-sided post is not derivable from 88's contract alone. Inside 74 the claims and scales are opaque, so the fact cannot be proved there. 66 owes it: `scales = powers(n)`, `n` the claims' count, and each claim's weight evaluates at `stack_log` coordinates (`StackClaimsOk`, `StackWeightRust.evaluate`).
  - This contradicts `campaign/scope-completeness.md` Section 2 ("Model-guarded … sufficient for completeness"): a Model-guarded callee is enough only where the caller proves the callee's mirror returns, from its own invariants. For the pure mirrors 74 calls with known shapes (`foldRowRust_eq`, `novelEvalRust_eq`, `inducedWeightRust_eq`, `eqEvalRust_eq`, `multilinearEvalRust`'s length test) it does. For the closure it does not, hence `BasisOk`.
- **The mirror cut** (`Defs`, all by `rfl` from `Model/Whir.lean`'s text): `whirLevels_cons` (a level is `foldRoundsRust` then `levelTail`, the body's text from the subspace on), `whirLevels_acc` (the rounds as `foldRoundsAcc`, `VerifyWhirW.Model`), `acc_zero`, `acc_succ` (a round then `roundK`, the push and the later rounds), `foldRound_eq` (`next_scalars(4)` then `afterNs`), `afterNs_eq` (the grind then `afterGc`), `afterGc_eq` (two samples, `roundVal`).
- **`RunAt env M a G k`**: `∃ tk, G = k.run tk ∧ TranscriptAt env M a tk`. `G` is the whole run at the entry (`runOf`); each part replaces `k` by what is left.
- **The locals in memory.**
  - `EVecF` (`alphas`): the length word and `EListAt` at the pointer.
  - `RVecF` (rounds): `foldWords`, each round's `alpha` then `beta` (the code's stores at labels 120 to 123).
  - `GVecF` (glued claims): `GluedClaimAt` with the scalar at `+56`, `fold_start` at `+72` (`Layouts.GluedClaim`), the weight as `GluedWeightEvaluate.GluedWeightAt`, the form `GluedWeight::evaluate`'s contract takes.
  - `WG`, sealed: `GVecF`, the root's `DigestAt`, and `GAp` (the glued claims' 80 bytes and their weights' buffers apart from `alphas`' and the rounds' buffers).
- **Why `GAp`.** Every callee of 74 writes only at or above the stack's limit or in fresh blocks (`VerifyWhirB.buf_frame`'s argument), so a call keeps everything live in the heap. 74's own stores into the heap are the pushes into `alphas`, the rounds and `glued`. `GAp` keeps the glued claims across the first two, `ApartV` (in `RdF`) keeps `alphas` and the rounds apart. Both are restored where a buffer is replaced: a grown or allocated buffer is fresh, and the other objects are live below `NEXT`.
- **The join invariants** (each its B twin with the run and values):

  | invariant | step | the claim | the run left |
  | --- | --- | --- | --- |
  | `VInvF` | 51 | `sp + 0x128`, `x23` (labels 16, 17, the back edge's `x23 := x8` at 603) | `whirLevelsRust … lv (pairs.drop lv) s` |
  | `RInvF` | 130 | `x25`, `sp + 0x138` (labels 95, 107, 116 to 119) | `foldRoundsAcc (F - r) c al rs >>= tail` |
  | `NInvF` | 138 | as `RInvF` | Ok: the slot's table `tbl`, `afterNs c tbl >>= kOf …`; Err: `G = none` and `ErrPay` |
  | `SInvF` | 164 | `x18`, `sp + 0x138` | `afterGc c tbl >>= kOf …`, the table in `x22`/`x25`, `x19`/`x20`, `x26`/`x27`, `x23`/`x24` |
  | `MInvF`, `GInvF` | 213, 222 | `RvF`: limbs `P1 ^ u0 ^ P4` | `kOf … (roundVal c tbl alpha beta)` |
  | `AInvF` | 241 | `x25`, `sp + 0x138` | `tail (c, al, rs)` |
  | `XF` | 625 | | `x25` the run's verdict |

  The intermediate invariants of the pushes (B's `QInvB`, `PInvB`, `TInvB`, `UInvB`) are internal to `RoundQ`.
- **What is left after this batch, in order.**
  1. The non-final level after the rounds (B's `MidA` .. `MidX`, `MidLevel`), with `levelTail`'s `else` branch. Callee forms: `Subspace::new`, the commit (`fromHalves`), `next_scalars(F)`, `read_ood`, `grind_check(17)`, `sample_queries`, `sample`, `powers`, `merkle`, and per query `Subspace::at`, `novel_eval`, `base_mul`, `lanes_of` (`ext_row`, `reserve`), `fold_row`, then the two glued pushes (`grow_one`), `memcpy` of the root. The batched loop by `batched_take_succ` (`VerifyWhirW.Model`).
  2. The final level (B's `FinA` .. `FinQ`), with `finalChecks_take_succ`, `terminal_take_succ`; `BasisOk` is used at `evaluate_basis` (step 815).
  3. `vloopF`, `total`, the `Table` theorem, then 66 functionally (its `BasisOk` discharge, `powers`' values).

## D2. Item 2: the callees' functional contracts

The brief lists `read_ood` (47), `merkle`'s rows, `GluedWeight::evaluate` (89), `induced_weight` (97), closures 86 and 88 as lacking functional contracts. The ledger (`notes/status.md`) and the tree say otherwise:

- 86, 88, 89 and 97 were proved functionally by tracks P3g and P3h (`Table/WhirP8P3g` `gluedWeightEvaluateW`, `inducedWeightW`, `evaluateBasisW`; `Table/WhirP8P3h` `lanesOfW`), each with a functional total `…F`.
- `read_ood` has `readOodSpec` (`Spec/Whir/Transcript.lean`, two-sided) at the image (`Table/WhirP8P2g` `readOod`), and `merkle` has `Merkle.specAlN` (two-sided, the rows in `Merkle.Post`) at the image (`Table/TranscriptP8P2f` `merkleAlN`).
- Their no-abort forms (`VerifyWhirB`'s `RoW`, `MkW`, ...) combine with those partial contracts by `HoldsT.of_holds`, and B forms with functional total forms by `HoldsT.and_both`. No new callee proof is needed for values.

What *is* missing is F1.

## F1 (finding). `Err` payloads are unconstrained, so 74's (and 66's) `Err` is not shown to differ from `Ok`

- **The code.** `verify_whir` returns `Result<(), VerifierError>` in `a0`, `Ok` the niche value `-1` (`Layouts.ResultUnit`). On a slot-returning callee's `Err`, it returns that callee's payload word as its own result:
  - label 24: `x25 := ` `derive_config`'s slot word at `sp + 0x148`, returned at 625;
  - label 877: `x25 := ` `next_scalars`' payload (`sp + 0x148`);
  - likewise `read_ood`, `sample_queries`, `merkle`, `sumcheck`, `Subspace::new`, `GluedWeight::evaluate`, `multilinear_eval`.
- **The contracts.** Every such callee's contract states only the slot's tag on `Err`:
  - `NextScalars.Post`'s `none` case: `m'.getMem (regs .x10) = Err.tag`;
  - `DeriveConfig.ConfigResultAt none`, `OodResultAt none`, `QueriesResultAt none`: the same;
  - `ResultEAt`: the same.

  Nothing excludes a payload of `-1`. `WhirPost`'s `none` case asks `x10 ≠ -1`, so it is not derivable from the callees' contracts. Section 2 of `scope-completeness.md` lists these as "Exact, with `Err` pinned on the Model's `none`": exact for a caller that forwards the slot, not for one that returns the payload in a register.
- **Is the spec false of the binary?** No. Every `VerifierError` the code constructs is a small constant: the payloads are written by constant stores.
- **What was done.** The parts take, for each slot-returning callee, a partial contract `…Pay` (`Holds` from the callee's partial precondition to `Defs.ErrPay m' (regs .x10)`: tag `-1` implies payload not `-1`) as a hypothesis, named and documented as an open callee obligation.
- **What is owed.** A second contract per callee (`derive_config` 75, `next_scalars` 44, `read_ood` 47, `sample_queries` 77, `merkle` 78, `sumcheck` 85, `Subspace::new` 76, `GluedWeight::evaluate` 89, `multilinear_eval` 90, and recursively the callees whose payload they forward), each a short partial proof that the payload is one of the code's constants. 66 and `walk` have the same issue wherever they return a callee's payload in `a0`.

## D3. Satisfiability

No new budget: `FnB`'s budget is `VerifyWhirB.PreB`'s `vwBudget`, bounded by `vwBudget_lt` (`Table/BoolB2a7`).

## D4. The parts (item 3)

Four subagents wrote them in parallel against the fixed `Defs`, which none edited. `RoundL` is mine.

| part | B twin | from | to | file |
| --- | --- | --- | --- | --- |
| `ent_okF` | `ent_okB` | pc 28 | `VInvF … 0` (pc 102) for the `cfg` `derive_config` returned, or `XF` (pc 1250) | `Entry` (A) |
| `lvl_okF` | `lvl_okB` | `VInvF … lv` | `RInvF … lv 0` (pc 260) | `Level` (A) |
| `exit_okF` | T's `exit_ok` | `XF` (pc 1250) | the return, `PostT ∧ WhirPost` | `Exit` (A) |
| `ns_okF` | `ns_okB` | `RInvF` | `NInvF` (276) | `RoundN` (B) |
| `gc_okF` | `gc_okB` | `NInvF` | `SInvF` (328), or `XF` | `RoundS` (B) |
| `mul_okF` | `mul_okB` | `SInvF` | `MInvF` (426) | `RoundM` (C) |
| `ga_okF` | `ga_okB` | `MInvF` | `GInvF` and `alphas` with room (444) | `RoundM` (C) |
| `pa_okF` .. `ps_okF` | `pa_okB` .. `ps_okB` | `GInvF` and room | `RInvF … (r + 1)` (260) or `AInvF` (482) | `RoundQ` (D), `RoundQMem`, `TrKeep` |
| `rloopF` | `rloopB` | `RInvF … r` | `XF` or `AInvF` | `RoundL` (me) |

- **Callee forms.**
  - `NsF`: `NsW` combined by `of_holds` with `NextScalars.spec` and with the open `NsPay`.
  - `GcF`: `GcW` combined with `GrindCheck.spec`. Its `Err` is in `x10`, not `-1` by the code's branch, so it needs no payload obligation.
  - `SaF`: `SaW` combined with `Sample.spec` through the general lemma `imp_post`. One contract carries both samples' sponges, because `rv_symT` takes one instance of a callee.
  - `DcF`: `DcW` with the open `DcPay`.
  - `MulW`, `GoW` and `AlW` are used as B states them.
- **Values.**
  - `rv_val` (`RoundM`): the folded claim's limbs are the code's XORs of `beta * c0`, `u0` and `alpha * (claim + alpha * w + beta * (c1 + c0) + u0)`. Proved from `Model.eMul_eq`, `Model.eAdd_eq` and `ring`.
  - `run_gc`: the two samples, by `rfl`.
  - `run_ns`: by `acc_succ` and `foldRound_eq`.
  - At `ps_okF` the run is `RInvF (r + 1)`'s by `rfl` through `roundK`, or `AInvF`'s by `acc_zero`.
- **Finding during the batch (worker D, `TrKeep`).** A `TranscriptAt` stated in a later memory does not show that its proof's buffers lie below the entry's `NEXT`. So a store into a fresh buffer (the pushes) is not known to keep it. `runAt_keep` proves it, from `BaseM`, `PreT` and the entry's `TranscriptAt` (`ht0`), which `pb_okF`, `ps_okF` and `rloopF` take. The glued pushes in the level tail will need the same.
- **Interface notes.**
  - `ent_okF` takes `TranscriptAt` and `DigestAt` at the memory after the prologue's 13 stores (step 14), not at the entry, and `ProofSafe`. `BaseM`'s frame allows writes to the transcript and the root, so facts at `m` cannot be carried inside the part. The functional `total_of` carries them across the prologue (`TranscriptAt.stack`, `Transcript.digest_keep`).
  - `ga_okF`'s continuation and `pa_okF`'s precondition carry `alphas` having room beside `GInvF`, as B's `GInvB` does through `QInvB`.
- **Heartbeats** (measured by `#count_heartbeats in` on scratch copies, set at about 1.5x):
  - `lvl_okF`: 320013, set to 480000;
  - `gc_okF`: 254119, set to 380000.

  The other parts run at the default limit.

## Evidence

- `lake build` of every module of `Proof/Whir/VerifyWhirW/` (`Defs`, `Model`, `Entry`, `Level`, `Exit`, `RoundN`, `RoundS`, `RoundM`, `RoundQMem`, `TrKeep`, `RoundQ`, `RoundL`): `Build completed successfully (5375 jobs)`, rc 0, no warning from these modules (`runW8p7/build5.log`). `Defs` was built (rc 0, `build1.log`, `build2.log`) before its commit.
- `rloopF` is pinned `[propext, Classical.choice, Quot.sound]` (`#guard_msgs`). The workers report the same axioms for every part.
- A grep finds no `sorry`, `admit`, `native_decide`, `bv_decide`, `implemented_by` or `axiom` in `VerifyWhirW/`. A python check finds no line over 120 characters and no en- or em-dash.
- Existing files changed: `README.md` (the `Proof/` bullet), `notes/status.md` (row 74's notes; it stays class C).

## Pre and Post (call sites)

No contract of a function was completed and no `Table` theorem was added, so there is no `sites2.py` table. `FnB`'s precondition at its one call site (66, `verify_stacked_opening`, step 88):

- `PreB`: 66's B proof gives it (`VerifyStackedOpeningB/Mid.lean` `midBB`).
- `WhirPreAl`: 66's `PreAl`.
- `BasisOk`: owed by 66 (D1).

`PostF`'s `WhirPost` is what 66's own `Post` (`StepPost`) needs after the call.

## One-directional posts

None new. `FnB` is two-sided; `BasisOk` and the `…Pay` obligations are hypotheses, not weakenings. `scope-completeness.md` Section 2 was not changed: D1 and F1 are findings against its text for the coordinator, not new one-directional rows.

## Not done

- **74:**
  - the non-final level after its rounds (B's `MidA` .. `MidX`, `MidLevel`);
  - the final level (`FinA` .. `FinQ`);
  - `vloopF`, the functional `total_of` (the prologue, carrying `TranscriptAt` and `DigestAt` to step 14), `total`, the `Table` theorem.

  Obstacle: size (B's Mid and Fin are about 7000 lines). The context of this run is spent on the plan and the first third.
- **66.**
- **F1's callee obligations:** `DcPay`, `NsPay`, and the later ones for `read_ood`, `sample_queries`, `merkle`, `sumcheck`, `Subspace::new`, `GluedWeight::evaluate`, `multilinear_eval`.
- **Helper duplication to merge:** `Level` keeps private copies of `buf_keeps`, `hdr_eq`, `glued_keep` (`RoundN`) and `wfoot_lt` (`RoundQMem`). `RoundM` keeps `wfoot_live` and `wg_heap` beside `RoundQMem`'s `wfoot_lt` and `wg_keep`.

## Where to look hardest

1. `Defs.levelTail`: it must be `Model.whirLevelsRust`'s text after the rounds; `whirLevels_cons` is `rfl`, so a mismatch fails the build.
2. `BasisOk` (D1): the one hypothesis on the mirror in `PreF`.
3. F1: the `…Pay` hypotheses in the parts.
4. `RoundM.rv_val` and `SaF`'s two-sponge form; `TrKeep.runAt_keep`.
5. `ent_okF`'s step-14 transcript and digest (D4, interface notes).

# Batch 2

- Branch `formal/rv64mc-partial-p7`. Base `89fe2fc64`. Head `9057f85cb`. Diff `89fe2fc64..9057f85cb`.
- Commits: `f95d32502` (the non-final level), `41f2406a7` (the final level), `61d1f6f5c` (merge of `formal/rv64mc-safety`, track P3q), `9057f85cb` (the callee obligations from P3q, `BasisOk` at the entry).
- Workers: A1 (`After`, `MidA`), A2 (`MidD`, `MidG`), C1 (`MidI`, `MidI2`), C2 (`MidO` .. `MidO4`), D (`MidT` .. `MidT3`), F1 (`FinA`, `FinA2`), F2 (`FinE` .. `FinE3`), F3 (`FinK` .. `FinK3`), F4 (`FinP`, `FinP2`), at most four at a time, each with the brief `runW8p7b2/BRIEF.md`. Mine: `MidDefs`, `FinDefs`, the `Defs` changes, `MidS`, `MidLevel`, `Fin`, `Pay`, `snF_ofT`.

## Summary

Proved: the non-final level from `Subspace::new` on (`MidLevel.midF`: `BMF` at step 260 to `VInvF (lv + 1)` at step 51, or `XF`), the final level (`Fin.fin7F`: `BFF` at step 649 to `XF`), and the callee obligations P3q makes provable (`Pay.lean`). Not done: `sn_okF` (`AInvF` to `BMF`/`BFF`, finding F3 below), hence `vloopF`, the functional `total_of`, `total`, the `Table` theorem and 66.

## E1. The fixed definitions (`MidDefs`, `FinDefs`, `Defs`)

- **The mirror cut.** `LvD` bundles a level's data; `levelTail_eq` (by `rfl`) splits `levelTail` into `Subspace::new`, then `fTail` or `mTail`; `mTail` .. `mE` cut the non-final branch at every call, `fTail_eq` and `fG` .. `fR` the final one. A wrong cut fails `rfl`.
- **The values.** `LvC` (`RdF` at `F` rounds, the claim's second limb, `BufBelow`: `alphas`', the rounds' and `glued`'s buffers end at or below `nb`), `SubF`, `SV` (a vector given by three words, live, at or above `nb`), `HighF`, `OodF`, `QsF`, `LamF`, `WtF`, `QV`, `HiKept` (words at or above `top` kept within a query); `FinV`, `FoldF`, `TailV`.
- **The joins**: `BMF`, `BFF`, `N3F`, `N8F`, `QHF`, `A3F`, `QEF`; `Fi4F`, `FCF`, `GLF`, `Fc3F`. Each is its B twin (with the side facts the B parts' continuations carry) ∧ the values ∧ `RunAt` of the cut.
- **Changes to batch 1's `Defs`** (unmerged, ours): `WG` gained `GOwn` (the glued claims' weights' buffers miss `glued`'s own buffer: the pushes write into it) and `GSmall` (`fold_start < 2^64`, a `Queries` weight's `message_log < 64`: `GluedWeight::evaluate`'s `Shape`, found by worker F4); getters `wg_own`, `wg_small`, an extra argument of `wg_of` (five call sites in batch 1's files updated). `PreF` drops `BasisOk` (E4).
- **Joins amended during the batch, on workers' findings** (each a missing fact, none false): the block length in `x8` (`BMF`, `BFF`, `N3F`; A2, F1: the code computes it at step 255 and passes it to `sample_queries` and `merkle`), `alphas`' length in `TailV` and the point's liveness in `GLF` (F4), the queries' liveness in `Fi4F` (F2).

## F3 (finding). The rate word at `sp + 0xb0` is in no invariant, so `sn_okF` cannot state the block length

- **The code.** Step 65 stores `[x25 + 8 lv]` (the level's `log_inv_rate`) at `sp + 0xb0`; step 255 computes `x8 := 1 << ((mu + [sp + 0xb0]) & 63)`.
- **The invariants.** No B, T or W invariant from the level's head (`VInvB`/`VInvF`) through the rounds (`RInvF` .. `AInvF`) records that word's value, nor the rates buffer's contents (B carries the folds' contents, `XB`'s `FoldsAt`, but not the rates'). So `sn_okF` cannot prove `BMF`'s `x8 = blockLength`. Worker A1's `sn_okF`, complete but for that conjunct, is in `runW8p7b2/A1/sn_okF_unfinished.lean`.
- **What is owed.** A rates analogue of `FoldsAt` carried from the entry (`derive_config`'s `PostW` gives the rates buffer's words) through every level (the buffer lies below `N0`, which every heap store of 74 and every callee leaves alone), and the word `[sp + 0xb0] = rate` carried through the round invariants (no round writes it). The least invasive place is `XB` (B), which every part already keeps; in W it means a new conjunct in `WG` or `RdF` and a keep obligation in every keep lemma (about 25 files). Not attempted in this batch.

## E2. The parts (workers)

| part | from (pc) | to (pc) | file |
| --- | --- | --- | --- |
| `ns1_okF`, `fh_okF`, `ns3_okF` | `BMF` (520) | `N3F` (570), `XF` | `MidA` |
| `ro_okF`, `gc1_okF`, `sq_okF` | `N3F` (570) | `N6F` (650), `XF` | `MidD` |
| `pw_okF`, `mk_okF` | `N6F` | `N8F` (704), `XF` | `MidG` |
| `qs_okF`, `hd_okF` | `N8F`; `QHF` (748) | `QHF 0`, `QEF` (1036), `XF`; `B0F` (782) | `MidI` |
| `at_okF`, `ne_okF`, `bm_okF` | `B0F` | `A3F` (836, 864) | `MidI2` |
| `er_okF`, `fr_okF` | `A3F` (836); `A5F` (990) | `A5F`; `QHF (j + 1)`, `QEF` | `MidO2` |
| `lo_okF` .. `cp_okF`, `cl_loopF`, `ex_okF` | `A3F` (864) | `A5F` | `MidO3`, `MidO4` |
| `gl1_okF` .. `le_okF` | `QEF` | `VInvF (lv + 1)` (102), `XF` | `MidT2`, `MidT3` |
| `f1_okF` .. `f4_okF` | `BFF` (1298) | `Fi4F` (1422), `XF` | `FinA`, `FinA2` |
| `f5_okF` .. `f9_okF`, `fqloopF` | `Fi4F` | `FCF` (1514), `XF` | `FinE` .. `FinE3` |
| `f10_okF` .. `f14_okF` | `FCF` | `GLF` (1648), `Fc3F` (1698), `XF` | `FinK` .. `FinK3` |
| `f15_okF`, `f16_okF`, `gloopF`, `f17_okF`, `glueF` | `GLF`; `Fc3F` | `XF` | `FinP`, `FinP2` |

Composition (mine): `qloopF` (`MidS`, `Total.loop` on `2^64 - j`), `midF` (`MidLevel`), `fin7F` (`Fin`), as B's `qloopB`, `level_okB`, `fin7B`.

- **Values in the query loop** are stated at the query's start `X0` and moved to its end by T's `IT` (heap below `X0`'s `NEXT`, frame words outside `QW`) and `HiKept` (words at or above `top`: the heap lies below the stack, `env.layout`).
- **The batched value**: `bOf … j = some b` in `x13`/`x21` at the head; a query's step by `batched_take_succ`; at the exit `bOf` at the count is `batchedRust` (`batchedRust_eq_take`). The mirrors `novelEvalRust`, `foldRowRust`, `SubspaceRust.new` are shown to return from the shapes, so the code's never-failing loop matches the mirror's `some`.
- **The checked loop** (F2): `finalChecks_take_succ`; a mismatch exits with `0x13` and the run `none`.
- **The glued loop** (F4): `terminal_take_succ`; at its end `terminalWeightRust = some w`.
- **Hypotheses beyond callee contracts**: `hcfg : deriveConfigRust (LOf regs) (regs .x12) = some cfg` (`sq_okF`, `le_okF`, `f3_okF`, `f13_okF`, as batch 1's `lvl_okF`), `ht0` (the entry's transcript: `qs_okF`, `p1_okF`, `p3_okF`, as batch 1's `pb_okF`), `hlast` (`f7_okF`, `f9_okF`, `fqloopF`, `gloopF`: the final level, from `fin_last`), and for the closure `WhirPreAl` and `BasisOk` (`f14_okF`).
- **Callee forms**: each part's B form combined with the callee's functional contract (`HoldsT.of_holds`, `HoldsT.and_both`), and the open payload obligations `NsPay`, `RoPay`, `SqPay`, `MkPay`, `ScPay`. Some workers took a callee's functional contract written out rather than by its name (`atF_of`, `neF_of`, `frF_of`, `gwF_of`, `meF_of`, `fk…_of`), to avoid importing unbuilt modules; the statements are the definitions' bodies, so the `Table` terms plug in.

## E3. Heartbeats (each measured with `#count_heartbeats in` on a scratch copy, set at about 1.5x)

`ro_okF` 275071 → 410000; `gc1_okF` 223714 → 340000; `sq_okF` 249892 → 380000; `pw_okF` 252962 → 380000; `fr_okF` 393118 → 590000; `gl1_okF` 743616 → 1120000; `p2_okF` 284316 → 430000; `p3_okF` 1061919 → 1600000; `f4_okF` 289634 → 435000. The rest run at the default limit.

## E4. Track P3q's obligations (`Pay.lean`)

- `nsPay_of` (from `NextScalarsPE.specE`; the `Ok` case: the slot's first word is a capacity below `2^63`, `vec_tag`), `roPay_of` (`ReadOodPE.specE`), `mkPay_of` (`MerklePE.specAlNE`), `dcF_ofE` (`DcW.and_both DeriveConfigPE.FnE`), `basisOk_of_pre` (the reviewer's `basisOk_at_entry`, from `PreB`'s `CtxB.sc` and the scales' length word of `CapT` and `WhirPreAl`'s captures).
- `PreF` drops `BasisOk`; the final level's `f14_okF` still takes `BasisOk`, which `total` will give by `basisOk_of_pre`.
- Still open: `SqPay` (`SampleQueriesPE.specE` asks `x12 ≠ 0`, which `SqPay`'s `TPre` lacks: a second form of `SqF` with the nonzero block length in its precondition, which `sq_okF` and `f3_okF` have, would discharge it), `ScPay` (`SumcheckPE.FnE` is a total contract over `PreF`, not `Sumcheck.PreS`).
- `snF_ofT` (`After`): `SnF` from `SubspaceNewW.FnT`, the form `Table/WhirP8P3f` gives (A1 noted that `snF_of` takes `Subspace.newSpec`, which no `Table` theorem gives).

## Evidence

- `lake build Rv64mc.Proof.Whir.VerifyWhirW.Pay Rv64mc.Proof.Whir.VerifyWhirW.Fin Rv64mc.Proof.Whir.VerifyWhirW.MidLevel Rv64mc.Proof.Whir.VerifyWhirW.RoundL Rv64mc.Proof.Whir.VerifyWhirW.Exit Rv64mc.Proof.Whir.VerifyWhirW.After` after the merge: `Build completed successfully (5709 jobs)`, rc 0, no warning from `VerifyWhirW` (`runW8p7b2/b5.log`).
- `#print axioms` (scratch): `midF`, `fin7F`, `qloopF`, `nsPay_of`, `roPay_of`, `mkPay_of`, `dcF_ofE`, `basisOk_of_pre`, `snF_ofT`, `levelTail_eq`, `fTail_eq`: each `[propext, Classical.choice, Quot.sound]`. Workers report the same for every part.
- `grep` finds no `sorry`, `admit`, `native_decide`, `bv_decide`, `implemented_by`, `axiom` in `VerifyWhirW/`; a Python check finds no line over 120 characters and no en- or em-dash.
- Peak memory per check 4.5 to 6.5 GB; at most four Lean processes of this track at a time.

## Pre and Post

No new contract of a function is complete and no `Table` theorem was added, so there is no `sites2.py` table; `FnB`'s call site (66) owes `PreB` and `WhirPreAl` (batch 1's D1, now without `BasisOk`).

## One-directional posts

None new.

## Not done

- `sn_okF` (F3), so `level_okF` (it would be `lvl_okF`, `rloopF`, `sn_okF`, `midF`, `fin7F`), `vloopF`, the functional `total_of` (the prologue carrying `TranscriptAt`/`DigestAt` to step 14), `total`, the `Table` theorem with `#guard_msgs`, and 66.
- `SqPay`, `ScPay` (E4).
- Helper duplication: several workers' files keep private copies of keep lemmas (`md_*`, `fa_*`, `fe_*`, `fk_*`, `fp_*`, `mt*`); `MidO`'s `wvec_keepO`, `sv_keepO` were renamed to avoid clashes.

## Where to look hardest

1. `MidDefs.levelTail_eq`, `FinDefs.fTail_eq` (`rfl` against `Model.whirLevelsRust`'s text) and the cut definitions.
2. The joins' value conjuncts against the listing (`runW8p7b2/listing.txt`): the frame offsets of `OodF`, `QsF`, `LamF`, `WtF`, `A3F`'s locals, `TailV`, `GLF`.
3. `WG`'s `GOwn` and `GSmall`, and D's proof that the pushes keep the old claims (`mt_wg_push`).
4. F3: whether a rates invariant belongs in B's `XB`.

# Batch 3

- Branch `formal/rv64mc-partial-p7`. Base `9057f85cb`. Head `3206a4eb7`. Diff `9057f85cb..3206a4eb7`.
- Commits: `09d0e205c` (74 closed: the rates, the payload forms, `Total`, the `Table`), `3206a4eb7` (66).
- Workers: R (`Round*`, `Fin*`), M (`Mid*`), T (`Table/WhirP8P7`'s 74 part), S66 (`Proof/Whir/VerifyStackedOpeningW`), with the brief `runW8p7b3/BRIEF.md`. Mine: `Defs` (the rates), `RoundN`, `Level`, `Entry`, `After` (`sn_okF`), `Pay`, `Total`, the 66 `Table` theorems.

## Summary

74 is proved functionally, two-sided, with no abort, at the image: `Table/WhirP8P7.verifyWhirF : VerifyWhirW.FnB e₀ …` (`Total.total`), and the windowed partial form `verifyWhirWF`. 66 likewise: `verifyStackedOpeningF : VerifyStackedOpeningW.FnB e₀ …` over `verifyWhirF`, `verifyStackedOpeningWF`. No callee obligation of 74 is open.

## G1. F3 closed: the rates

- **What.** `Defs.RtAt env top rp rates rd M` (irreducible): the rates' words at `rp`, below an existential bound `N ≤ NEXT` at or below which `alphas`', `glued`'s and (with `rd`) the rounds' buffers start unless empty (`FreshN N`). `RtF` reads the pointer from `sp + 0x70`. Carried: `VInvF` (at `x25`, `rd = false`), `RdF`'s seventh conjunct (so every round join and, through `LvC`, every mid and final join), `MidT.MtN` (the glued pushes). The round joins `RInvF` .. `AInvF` (and `RoundQ`'s internal ones) carry `M.getMem (rtSlot top) = ofNat rate` (`sp + 0xb0`).
- **Why this cut.** The rate word is only alive from step 65 to step 251: steps 418 and 457 reuse `sp + 0xb0` in the query loop, so it could not go into `RdF` (which the mid level keeps). The buffer has to reach the next level's head, so it rides on `RdF`, whose keep is central (`rdF_keep`, one new hypothesis `h70` for the pointer's frame word, which only step 91 writes). `XB` (B, merged) is untouched. The bound `N` rather than `N0` because `RdF` does not take `N0`; apartness from the pushed buffers is then carried by `FreshN N` itself, re-established at a grow by `FreshUp`'s fresh case.
- **Claims and evidence.**
  - `ent_okF` (`cfg_rates`, from `derive_config`'s `ConfigAt`): `N = NEXT` after the call, `alphas`/`glued` empty.
  - `lvl_okF`: the word loaded at step 64 is `rates[lv] = cfg.logInvRates.getD lv 0`, the pair's `rate` (`rtAt_word`, `drop_pairs`), spilled at 65 and kept through the alloc; `rdF_new` builds `RtF` with the rounds' fresh buffer.
  - Pushes: `RoundQMem.f_push`, `f_six` (`rtAt_keep` with `rtAt_below`), `MidT.mtV_push`; grows: `ga_okF`, `mtV_grow`; calls and spills: `rtAt_heap`.
  - `le_okF`: `x25` reloaded from `sp + 0x70` at step 619, `RtAt` at `rd = false`.
  - `After.sn_okF`: `x8 = 1 <<< ((mu + rate) % 64)` by `bl_word`.
- **Checked:** the listing (`runW8p7b2/listing.txt`) has stores to `sp + 0x70` only at step 91 and to `sp + 0xb0` at 65, 418, 457.

## G2. `SqPay`, `ScPay`, `DcPay`

- `MidD.SqFE` (precondition plus `x12 ≠ 0`), `sqFE_of` from `SqW` and `SampleQueriesPE.specE`; `sq_okF` and `f3_okF` discharge `x12 ≠ 0` from `x8 = blockLength` (`md_bl_ne`). `SqF`, `sqF_of` and `SqPay` deleted.
- `FinK.fkScF_ofE` from `ScW` and `SumcheckPE.FnE` by `and_both`; no second precondition was needed (`SumcheckB.PreB` contains `SumcheckT.PreT`, worker R). `ScPay`, `fkScF_of` deleted.
- `ent_okF` now takes `DcF` (`Pay.dcF_ofE`); `DcPay`, `dcF_of` deleted.

## G3. Composition (`Total`)

`level_okF` (`lvl_okF`, `rloopF`, `sn_okF`, then `midF` or `fin7F`), `vloopF` (`Total.loop` on `2^64 - lv`), `total`: the prologue, then `ent_okF` with the entry's `TranscriptAt` and `DigestAt` carried to step 14 (`TranscriptAt.frameF` over the 13 frame stores; the root's words by `getMem_setMem_ne`, the root at or above `top`), `exit_okF`, `BasisOk` by `basisOk_of_pre`. Heartbeats: `total` used 286743 (`#count_heartbeats`), set 430000.

## G4. 66 (worker S66)

- `VerifyStackedOpeningW.FnB`: `HoldsT` from `PreB ∧ PreAl ∧ cs ≠ []` to `PostT ∧ StackedOpening.Post` (`StepPost` of the Model, two-sided; the over-512 exit `a0 = 29` against the Model's failing `require`, `run_big`).
- **`cs ≠ []` (a strengthening of the precondition, not a weakening of the post).** With no claims `powers(gamma, 0)` returns a vector whose pointer no contract states, and 74's `BasisEnvAt` asks the scales `EVecAt` (live), so 74's `PreF` cannot be discharged there. `walk` always passes at least two claims (`Model.walkBodyRust`); owed by `walk`, added to `notes/walk-obligations.md`.
- 74's `PreF` at step 88: `PreB` from `midBB`'s proof; `WhirPreAl` by `whirPreAl_of` (transcript at the sample's state, target from `dot`'s `Dot.Post` with `dotRust_eq`, root kept, `BasisEnvAt` at `sp + 0x18`). After the call `WhirPost` gives 66's `Post` (`run_ok`, `sPost_of_whir`).
- Heartbeats: `loopF` 913205, set 1370000; `midAF` 252868, set 380000 (measured by the worker).

## Pre and Post (call sites)

- 74's `FnB`: its one call site is 66's step 88, discharged by `VerifyStackedOpeningW` (G4). `PostF`'s `WhirPost` is what 66's post uses.
- 66's `FnB`: owed by `walk` (42) at step 697 (`notes/walk-obligations.md`): `PreB` (as for no abort), `PreAl`, `cs ≠ []`.

## Satisfiability

No new budget: 74's is `vwBudget` (`vwBudget_lt`, `Table/BoolB2a7`), 66's `svBudget` (`svBudget_lt`).

## One-directional posts

None: both contracts are two-sided.

## Evidence

- Full rebuild in import order, at most four modules per `lake build` (`runW8p7b3/bin/full.sh`, log `runW8p7b3/full.out`): every `VerifyWhirW` module, `Total`, `Table.WhirP8P7`: `ALLOK`, rc 0, no error or warning from these modules.
- `lake build Rv64mc.Proof.Whir.VerifyStackedOpeningW` (each module first) rc 0; `lake build Rv64mc.Table.WhirP8P7` with the 66 theorems rc 0 (`tbl3.log`).
- `#guard_msgs in #print axioms`: `VerifyWhirW.total`, `Table.WhirP8P7.deriveConfigDcW`, `verifyWhirF`, `verifyWhirWF`, `verifyStackedOpeningF`, `verifyStackedOpeningWF`, `VerifyStackedOpeningW.fnB`: `[propext, Classical.choice, Quot.sound]`.
- A Python check over the changed and new files finds no line over 120 characters, no em- or en-dash, no `sorry`, `native_decide` or `axiom`.

## Not done

- **The `Table` theorems are at `e₀` only**, not at every `e₀.lowerHeap h` (as `BoolB2a7.verifyWhirB` is): the callees' functional contracts are proved over `alloc`'s total contract, which reads `hend : e₀.heapEnd = 0x78000000`. A lowering per callee (as `DeriveConfigB.combine`) would be needed. Whether `walk`'s proof needs the lowered form is for the coordinator.
- **Helper duplication not merged**: `FinA.fa_vals_keepN` duplicates `MidA.vals_keep`'s old narrow form (M widened `vals_keep`'s frame range, which two final-level parts cannot supply); `VerifyStackedOpeningW/Keep.lean` restates `FinK3`'s keep lemmas (`evec_keep`, `sw_keep`, `claims_keep`); batch 2's private copies (`md_*`, `fa_*`, `fe_*`, `fk_*`, `fp_*`, `mt*`) stay. Not cheap: each merge rebuilds the `VerifyWhirW` cone.
- Heartbeats of `lvl_okF` (480000, measured 320013 in batch 1) were not re-measured after adding the rate's facts; it builds at the limit's setting.

## Where to look hardest

1. `Defs.RtAt` and its keep lemmas; that `rpSlot`/`rtSlot` are the frame words the listing writes (steps 91, 65) and that nothing else writes them between levels/rounds.
2. `After.sn_okF`'s `x8` (`bl_word`): the shift `1 <<< ((w + v) &&& 63).toNat` against the Model's `1#64 <<< ((mu + rate) % 64)`.
3. 66's `cs ≠ []` and its `walk` obligation.
4. The `e₀`-only `Table` theorems.

## Coordinator note (review R1 of batches 1 to 3)

Clean; squash-merged. Fixed at merge: `lvl_okF` limit 530000 (measured 353472 by the reviewer), `Defs.lean` line 9 rewrapped, the `NsPay`/`RoPay`/`MkPay` and `Err` payload docstrings now say discharged in `Pay`, the README no longer lists `BasisOk` in `FnB`'s precondition. Duplicate keep lemmas remain (`FinA.fa_vals_keepN`, `VerifyStackedOpeningW/Keep`, `md_*`, `fa_*`).

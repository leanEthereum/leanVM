# Defence: wave 8, track P3q (error payloads, evaluate_basis two-sided)

- Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-partial-p3q`.
- Base `ffbcd4875`, head `942fb3a29`, diff `ffbcd4875..942fb3a29`.
- Commits:
  - `ef9113214`: the payload contracts (item 1), with the F1 note (item 3).
  - `942fb3a29`: `evaluate_basis` (item 2), with the D1 note (item 3).
- Paths are relative to `formal/rv64mc/`.

## D1. Which callees need a payload contract (item 1's list)

- **What.** I traced every `Err` exit of `verify_whir` (74) in the compact listing of its template (`scratchpad/runW8p3q/vw2.txt`, internal labels).
  - Its result register `x25` gets a callee's slot word at `+ 8` after these callees:
    - `derive_config` (labels 24 to 27, then 625);
    - `next_scalars` (877);
    - `read_ood` (299, then 877);
    - `sample_queries` (328, then 675; 698, then 877);
    - `merkle` (355, then 678; 714, then 879);
    - `sumcheck` (777, then 876);
    - `GluedWeight::evaluate` (838, then 873);
    - `multilinear_eval::<E>` (861, then 873).
  - `grind_check`'s `x10` is returned only where it is not `-1`, by the branch (163, 310, 669).
  - `verify_stacked_opening` (66) returns 74's `a0` unchanged (its listing ends at the call, 88, then the epilogue).
  - `walk` stores the constant `-1` as its own `Err` tag at every error exit traced: 42, 216, 222, 225, 228, 232, 189, 408, 412, 489, 614, 624, 628, 708 to 711. Its `Ok` stores `6`. So its callees' payloads do not decide its verdict.
- **Inside the callees.** The listings `c_*.txt` show what each forwards:
  - `read_ood` forwards `next_scalar`'s payload;
  - `sumcheck` forwards `sumcheck_round_poly`'s;
  - `sumcheck_round_poly` forwards `next_scalar`'s, `next_scalars`' and `grind_check`'s;
  - `next_scalar` forwards `next`'s, which is the constant `2`;
  - `GluedWeight::evaluate` tail-calls `induced_weight`, whose code is `0x12`.
- **Finding (corrects P7's F1 list).** `ResultEAt m a none` (`Spec/Transcript/Repr.lean:131`) already includes `m.getMem (a + 8) ≠ ResultUnit.Ok.tag`. So every `Result<E, VerifierError>` callee is already done by its existing two-sided post: `next`, `next_scalar`, `induced_weight`, `GluedWeight::evaluate`, and both `multilinear_eval`s (`MultilinearEvalE.Post`, `MultilinearEvalKV.Post` are `ResultEAt` of the Model).
- **`Subspace::new` (76).** It returns `Self` (`whir.rs:124`), and 74 does not branch after the call at label 247. It needs no payload contract; P7's list was wrong here. The brief's "126" is `subspace_roots`, which returns no `Result` either.
- **What is left.** The niche-encoded callees: 75, 47, 77, 78, 85, and 107 inside 85. Function 44 was already done (`NextScalarsPE`).

## D2. The predicate and the contract shape

- **What.** `Spec/Runtime/ErrPay.lean` defines `NotOk M a := M.getMem a = -1 → M.getMem (a + 8) ≠ BitVec.ofNat 64 ResultUnit.Ok.tag`.
  - It is P7's `VerifyWhirW.Defs.ErrPay` word for word.
  - It has another name in another namespace, so the two do not clash when P7 merges. The conversion is `id`.
- **The contracts.** Each new contract is the existing one with the same `Pre`, `Out` and ghosts, and the post `Post ∧ ErrPay.NotOk m' (regs .x10)`:
  - partial: `specE`, `specAlNE`;
  - total: `FnE`, with its windowed partial `specWE` by `holds_abort_code`, as `ofT`.
- **Why.** The preconditions are unchanged, so every call site's discharge of `Pre` is the existing one, already used at 74 by P7's parts. P7 combines the new contract by `HoldsT.of_holds` or `and_both`, as `dcF_of` and `nsF_of` do.
- **Its open hypotheses.** P7's `DcPay` (`Holds` from `DeriveConfig.Pre`, windows-free) is not what is proved. `derive_config` has only a windowed, total-based functional contract.
  - P7's `DcF` (from `DeriveConfigB.PreB`) follows from `DcW.and_both deriveConfigFE` where `PreB` implies `DeriveConfigT.PreT`.
  - `NsPay` follows from `NextScalarsPE.specE` by `Holds.mono`.
- **One-directional posts.** None new. `NotOk` is a fact on the `Err` branch, added to two-sided posts.

## D3. The payload contracts (sub-agents A1, A2, A3; I reviewed their reports and the build)

| fn | module | Table theorems | `Err` payloads (labels) | re-proved |
| --- | --- | --- | --- | --- |
| 75 `derive_config` | `Proof/Whir/DeriveConfigPE` | `WhirP8P3q.deriveConfigFE`, `deriveConfigWE` | `16` (128), `17` (130, unreachable by `exitW`) | `ret_okE`, `totalE`; `Ok` by `cfg_none` / `notOk_of_some` |
| 77 `sample_queries` | `Proof/Whir/SampleQueriesPE` | `WhirP8P3q.sampleQueriesE` | `1` (19 to 22) | `fin_okE`, `okE` |
| 47 `read_ood` | `Proof/Whir/ReadOodPE` | `WhirP8P3q2.readOodE` | `grind_check`'s `x10` (12 to 17, `≠ -1` by the branch at 13); `next_scalar`'s word (30 to 35, `ResultEAt none`) | `err_okE`, `tail_okE`, `okE` |
| 78 `merkle` | `Proof/Transcript/MerklePE` | `TranscriptP8P3q.merkleAlNE` | `1` (10), `4` (50), `5` (48), `6` (65), `7` (98), all stored at 66 to 68 | `loop1E`..`loop3E` over `EInvE`, `err_okE`, `okE` |
| 107 `sumcheck_round_poly` | `Proof/Transcript/SumcheckRoundPolyPE` (+`Ret`, `Ns`) | `TranscriptP8P3q2.sumcheckRoundPolyFE`, `…WE` | `next_scalar`'s (74 to 77), `grind_check`'s (128 to 130), `next_scalars`' (132 to 134, by `NextScalarsPE.specE` through `NsFE`) | exits, `join_cWE`, `b_n1WE`, `a_nsWE`, `b_nsWE`, `keptE`, `totalE` |
| 85 `sumcheck` | `Proof/Transcript/SumcheckPE` (+`Parts`) | `TranscriptP8P3q2.sumcheckFE`, `sumcheckWE` | `sumcheck_round_poly`'s (92 to 96) | `rp_okWE`, `err_okWE`, `loopWE`, `keptE`, `totalE` |

- **The `Ok` branches.** In each, `NotOk` holds because the slot's first word is a `Vec` capacity, `< 2^63` (`VecAt.cap_lt`).
- **The Table theorems' hypotheses.** They are those of the existing theorems they parallel: keccak tables, clmul table, WHIR query and `log2_strict` data, `hnext`, `hend`.
  - `sumcheckRoundPolyFE` takes `next_scalars` as `nsFE_of (TranscriptT4.nextScalars …) (TranscriptP8P6e.nextScalarsE …)`.

## D4. `evaluate_basis` two-sided (item 2)

- **What.** `Proof/Whir/EvaluateBasisC.lean`:
  - `PreC := EvaluateBasisW.PreF ∧ StackClaimsOk (x12) (claims ptr) (count) m`.
  - `PostC := ∃ v, basisRust cs scales point = some v ∧ x10, x11 = limbs v`.
  - `FnC` (total, `AbortStop`), `specWC` (windowed partial), and `FnBC` (with no abort: `EvaluateBasisB.PreB ∧ BasisPre`, within `ebBudget`, `PostC`).
  - Table theorems in `Table/WhirP8P3q3`: `evaluateBasisFC`, `evaluateBasisWC`, `evaluateBasisBC`.
- **Why it needs no re-execution.** That the Model answers is a fact of the entry's memory:
  - `wfit_of_at`: `StackClaimsOkB.WeightOk n` together with `StackWeightAt` gives the Model-level `WFit n`. The three cases are read off the niche tag, the `Vec` length words, and the `PlacedRing`'s capacity `< 2^63` (so neither tag).
  - `evaluate_isSome`: a fitting weight's mirror answers at every point of length `n`, by `eqEvalRust_eq`, `RingWeightRust.evaluate_eq`, and `selectorPointRust`'s and `drop`'s lengths.
  - `basis_isSome`: `mapM` answers, and `dotRust` answers since `PreT` says the scales' length word equals the count.
  - So `fnC` is `EvaluateBasisW.FnT` by `TContract.mono`. The post map has the precondition, takes the `v` from `basis_some`, and `BasisPost` gives the result.
- **"Fails exactly where it fails".** Under the precondition neither fails: `FnBC` says the binary returns (`EvaluateBasisB`, no abort) and the Model answers.
  - Outside `StackClaimsOk` the Rust code panics (`assert_eq!` in `eq_eval`, `ring_weight`, `dot`; the slice in `eq_above`). That is not proved here; doing so would need two-sided contracts of `dot`, `eq_eval`, `eq_above`, `RingWeight::evaluate` and `StackWeight::evaluate`.
  - The precondition costs no caller anything new: `StackClaimsOk` is already in `EvaluateBasisB.PreB`, which 74's B proof establishes at its call (`VerifyWhirB/FinDefs.lean:280`).
- **74's `BasisOk`.** `basisOk_of` states it: `ClaimsAt env M ptr cs`, `StackClaimsOk n ptr cs.length M` and `scales.length = cs.length` give `∀ pt, pt.length = n → (basisRust cs scales pt).isSome`. That is P7's `BasisOk cs scales n` unfolded. 66 holds all three at its call to 74 (its B proof's `StackClaimsOk`, and the scales from `powers(n)`).
  - Not discharged here: 66's functional proof does not exist yet.
- **Call sites.** `sites2.py Closure1` lists one site, 74's step 815.
  - `PreC`'s `PreF` is 74's existing argument for `evaluateBasisW`.
  - `StackClaimsOk` is 74's B argument.
  - `PostC` is used by 74's final level (P7 item 2), replacing `BasisPost` plus `BasisOk`.

## Evidence

- Final builds, from `formal/rv64mc`, both rc 0, no warning from these modules (only the existing module-system warnings):
  - `flock $S/lake.lock timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Spec.Runtime.ErrPay Rv64mc.Proof.Whir.DeriveConfigPE Rv64mc.Proof.Whir.SampleQueriesPE Rv64mc.Proof.Whir.ReadOodPE Rv64mc.Proof.Transcript.MerklePE Rv64mc.Proof.Transcript.SumcheckRoundPolyPE Rv64mc.Proof.Transcript.SumcheckPE Rv64mc.Table.WhirP8P3q Rv64mc.Table.WhirP8P3q2 Rv64mc.Table.TranscriptP8P3q Rv64mc.Table.TranscriptP8P3q2` gave `Build completed successfully (6108 jobs)` (`build-pay.log`).
  - `… lake build Rv64mc.Proof.Whir.EvaluateBasisC Rv64mc.Table.WhirP8P3q3` gave `Build completed successfully (6202 jobs)` (`build-ebc.log`).
- Every new `Table` theorem is pinned `[propext, Classical.choice, Quot.sound]` by `#guard_msgs`.
- A Python check found no line over 120 characters. Two lines were fixed: a docstring in `MerklePE`, and a 121-character `#guard_msgs` on a Proof theorem in `SumcheckRoundPolyPE`, removed because the Table pins cover it.
- A grep found no `sorry`, `admit`, `native_decide`, `bv_decide`, `implemented_by`, `axiom`, en-dash, em-dash or `maxHeartbeats` in the new files. No heartbeat raises.

## Not done

- The contracts are not wired into P7's `VerifyWhirW`: that branch is not merged here.
- `BasisOk`'s discharge at 66 is stated (`basisOk_of`) but not applied: there is no functional proof of 66 yet.
- `evaluate_basis` two-sided outside `StackClaimsOk` (D4).
- `walk` needs no payload contract (D1). This rests on the traced exits, not on a proof.

## Where to look hardest

1. D1's claim that `ResultEAt none` already covers the `Result<E, _>` callees.
2. `walk`'s `-1` tags: an argued, not proved, reading of the listing.
3. `EvaluateBasisC.wfit_of_at`'s `PlacedRing` case: the tag reasoning from the ring weight's capacity.
4. `MerklePE`'s copied loops, `loop1E` to `loop3E`: their only change is `herr`'s invariant.

## Coordinator note (review R1)

D4 is wrong: `basisOk_of` is not applied at 66, and its hypotheses all hold at 74's entry (`ClaimsAt` and the count from `WhirPre`'s `BasisEnvAt`, `StackClaimsOk` from `CtxB.sc`, the scales' length from `CapT`; the reviewer's `basisOk_at_entry` in `review/w8p3q/Probe2.lean`), so 74 discharges `BasisOk` itself; the scope note and row 88 are corrected. `NsPay` from `NextScalarsPE.specE` needs `VecAt.cap_lt` in the `Ok` case. `derive_config`'s code 17 is unreachable (`totalE`). The defence numbers instructions by `compact.py` labels, `MerklePE` by template steps.

# Wave K2's defence (track K: `keccak::open` and `verify_layer`)

- **Worktree:** `/home/devops/leanEthereum/leanVM-t13`, branch `formal/rv64mc-faithful-wk2`, from K1's head `c9d8827e2`; merged on the way: K1's review fixes (`16fc9dba9`), the T1/F1 integration (`a6ced6652`), the faithful base with T2 and A0 (`d8755be31`).
- **Head:** `f0825084c`. Commits: `git log --first-parent c9d8827e2..f0825084c` (37, listed in the coordinator's report).
- **Brief:** `waves.md` 3.5 wave K2, corrected by K1's maps (`9bbbb9934`, `0e83e2e57`); the review of K2's statements (`scratchpad/review/review-wk2-statements.md`); WFcommon 13 (one working agent for track K).

Every theorem below is pinned to `[propext, Classical.choice, Quot.sound]`; no `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`. Every declaration is under 1M heartbeats; the raised limits are about 1.5 times the measured use, with the reason beside each. Builds: `lake build Rv64mcFaithful.ProofF.Keccak.VerifyLayerImage` (6,050 jobs) and `...Keccak.OpenImage` (6,116 jobs with both), rc 0; no warning from these modules but the toolchain's module-system advisory for importing `Mathlib.Tactic.IntervalCases` in `Open/ModelC.lean` and `Open/PEntry.lean` (as in `Rv64mc/Heap/Bound.lean`; review round 2, R2-3).

## 1. What is proved

| function | theorem | hypotheses |
| --- | --- | --- |
| `verify_layer` | `Keccak.VerifyLayer.total_image` (every `need ≥ GenF.Needs`, 32,064) | `TrKeepT`, `TrSpongeT` (T's announced `TranscriptAtH.keep` and `.of_sponge`); T's `NextScalarsC`, `GrindCheckC`, `SumcheckC` and F's `EqKernelC` (no image theorem yet); `hae`, `VlData`, `ClassMaskData`, `LtData`, `KeccakFData`, `stackLimit % 8 = 0` |
| `keccak::open` | `Keccak.Open.total_image` (every `need ≥ GenF.Needs`, 3,280) | `TrKeepT`; `SumcheckC`, `EqKernelC`; `hae`, `ClassMaskData` |

Both come from `total_of` (`Keccak/VerifyLayer.lean`, `Keccak/Open.lean`), `total_of_parts` applied to every part goal (39 for `verify_layer`, 10 for `open`), each a theorem in `Keccak/VerifyLayer/P*.lean` or `Keccak/Open/P*.lean`. Every other callee is discharged by its image theorem on the base or in K1.

## 2. The statements (frozen, reviewed, repaired)

- **Contracts.** `VerifyLayerC`, `OpenC` (`*/Defs.lean`): `ContractXTH`, two-sided over `(Model.verifyLayerRust shape step c).run t` and `(Model.openRust …).run t`; `Fail` the transcript callees' panics in the Model's order (`vlFail`, `openFail`), each a Model failure, not a fallback (K2 review C1, T's exact-stop shape, needing nothing from K3); the result's blocks fresh, the live set up to `Perm`; the transcript at T's `TranscriptAtH` with its blocks explicit, `TranscSlotPre`, the transcript on the caller's stack (C3), the slot apart from the `Proof` and its blocks (C4); `|weights| = 1600` (C2, C6); `step < depth ≤ 24`, `|mu| = 16`, the tail bounds; posts keep `proofAddr` so `verify_keccak` chains the calls.
- **Cut predicates** (`*/Cuts.lean`): 47 for `verify_layer` (the 14 diamond joins among them), 9 for `open`; each walked against the code by path-aware liveness (every register and frame slot read before written pinned); window facts for every region loaded through; checked by `capture.py --cut` on the 36 fixtures and by the unit drivers (`wk2_verifylayer.py`, `wk2_open.py`) on the paths the fixtures never reach (unchecked transcript, forwarded `Err`s, failing callees, `absorb`'s panic).
- **Callees:** T's and F's statements imported (`Keccak/Pending.lean` re-exports; F's `EqKernelC` verbatim from `wf3` `0cd273a88`, flagged).

### Statement changes made during the proofs (after the review's round 1)

Each was found by a prover, as an unprovable goal with its stuck executor state, and made the smallest change; each comes with its Python twin where it has one.

| commit | change | found proving |
| --- | --- | --- |
| `94991bb11`, `40deca06c` | `RcTab` (the round constants) below the stack limit, finally as `a + 184 < stackLimit` (what the image gives) | `GS1`, `GR` |
| `81355d81f`, `6259a19b6` | `Ok.hDA..hDA3`, `Fx.hDA`: the link's `ALLOCATOR` references are the image's allocator static | `GT1`, `GE0` |
| `accb3a695` | `Ladder 0`: a product to free (`pcap ≠ 0`) | `GL0` |
| `5e7007c62` | `Ok.hNB`: the second `sumcheck`'s static `None`s end below the stack limit (discharged at the image) | `GAA` |
| `d61103907` | `ErrAt` keeps `¬ openFail` | `ErrGoal` |

These change frozen statements after the round-1 review; they need the review's second round.

## 3. Hypotheses owned elsewhere

- `TrKeepT` (in `VerifyLayer/ModelB.lean`) and `TrSpongeT` (in `VerifyLayer/PU.lean`): T's announced lemmas (`Shared/Lemmas/Transcript.lean`), stated over a frame in the form K uses; T's lemmas imply them, and the hypotheses disappear when T lands them (WFcommon 7: no private copy).
- `NextScalarsC`, `GrindCheckC`, `SumcheckC` (T), `EqKernelC` (F): their owners' image theorems close them.

## 4. Where to look hardest

- The cut predicates the fixtures never reach (the five forwarded-`Err` cuts, the unchecked path): checked by the unit drivers only.
- `vlFail`'s Model order against `verifyLayerRust`'s binds (`ModelE.lean`).
- The two straight-line products of `open` (`PInner`, `PLane*`): staged at liveness-minimal labels with the partial masked products named (`ModelCl`), closed by `ModelProd`'s and `ModelLane`'s field identities.
- The review's remaining Python gaps: `verify_layer`'s `Io` `EBuf`/`RcTab` and `C1093`/`C1193` beyond the shared parts; `open`'s loop cuts sampled (the first three visits per call, then one in 61).

## 5. For consolidation

Helpers to share (listed per module in the commits): `ModelB`'s keep lemmas, `PZ`'s heap-call helpers (`tslot_pre`, `CallW`, `heap_call`, `base_call`), `PSumC`'s `FW` write-set lemmas, `PAA`'s `evec_eslice`, `PY`'s `ebuf_eslice`, `Open/Keep`'s frame keeps. Near-duplicates to merge: `tr_top`/`tr_stepO`/`tr_stepT`, `own_keep`/`c857_mk`, `piecesAt_of248`/`piecesAt_of`, `Ok.fr`/`Ok.frame`.

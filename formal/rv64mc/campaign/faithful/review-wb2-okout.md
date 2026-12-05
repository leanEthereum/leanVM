# Review: `OkOut`'s claims capacity and `¬ Fail` (wave B2 cut amendment, e3e224269c)

Scope: the diff of e3e224269c under `Rv64mcFaithful/ProofF/Bus/VerifyBusBalance/` (`Cut.lean`, `FailSplit.lean`) and `campaign/faithful/contract-fuzz` (`bus_b2_cuts.py`, `fuzz_b2_cuts.py`, the logs), checked against the template listing (`vbb.lst`), `Defs.lean`, `FormEval/Defs.lean`, the map's part table and `SOutOk.lean`. I formed the view below before reading `wb2-defence.md`, then compared.

## Verdict

**Merge.** No blocking finding. Every new field can be derived at every hand-over into its cut from the source cut, the callee posts and the code's own checks. The two loop back-edges and the no-block skip have no off-by-one. `vbbFail_split` is a proved iff over Model values only. `OkOut.no_fail` follows from `SOut`'s fields by `not_vbbFail` alone (checked by type-checking, below). The capacity `4` is stated by every cut from `Cl` to `SOut` through fields that already existed. Nothing that existed was changed. The findings below are non-blocking follow-ups.

## What was checked

**Derivability per hand-over** (listing labels; the map's parts B24 to B38):

| into | edge | how each new field follows |
| --- | --- | --- |
| `Fin` 2208 | B24 from `Mem` 2121 | `pt_mem`, `pt_bc`: 2122 `geu x12 (sp+0x130)` and 2127 `geu x12 (sp+0x128)` fall through, so they are not the stubs 3538 and 3544. `x12 = pt.length` (`Mem.point_len`). |
| `Cl` 2293 | B25 | `Fin`'s two, then `mem_len` from `try_map`'s post at 2228 (columns 0 and 1). The Model fact `nextScalars 2` of length 2 gives it too. |
| `Bs`, `Bp` | B26, B27 | carried over |
| `Chkd` 2668 | B28 from `Bp` | `eval`: on the checked path `EvaluatePost` (`Bytecode/Evaluate/Defs.lean:74`) gives `¬ EvaluateFail bc (V.bpoint l)` at `EvalCall` 2452 (inside B28, an auxiliary cut, not a boundary). An `Err` from the `dot` or `require` exits before `Chkd`. On the unchecked path `tb.checked = false`. |
| `SInv 0` 2797 | B31 (2793 `Lgoto 2797`) | `early` from `Chkd`'s four. `sides_ok` holds vacuously over `range 0`. |
| `BInv 0` 2930 | B32 and B33 (2885 `Lgoto 2930`) | carried over. `blocks_ok` holds vacuously over `take 0`. |
| `AsForm` 3015 | B33 | `blk_owner`: 2937 against `sp+0x160 = |tables|` (`LoopAt.words`), with `|fj| = |fs|` (`List.modify`). `blk_side`: 2944 against the current row's length, which equals `fs`'s. `blk_coords`: the countdown `x19` (`sp+0x110 = |sw|+1`, decremented at 2995, tested at 2996) panics exactly when `|coords| > |sw|`. An empty block makes no test, which is still sound. |
| `Pw` 3156 | B34 | `blk_table`: 3018. `blk_rows`: 3021. Both lie before the meet at 3156, the `log_rows = 0` skip (3025 to 3153) included. |
| `EvCall` 3254 | B35 | carried over |
| `BInv (j+1)` | B36, 2886 to 2929 | `x23 = sp+0x190 + 1` (2889 and 2890, with `EvCall.blk`: `sp+0x190 = j`). `blocks_ok` follows from `take (j+1) = take j ++ [b]` (`EvCall.block`), `EvCall`'s five `blk_*` and `¬ FormFail` from `FormEvalPost`. `EvCall.pre`'s form and padding are exactly the `FormFail` arguments of `blocks_ok`. |
| `BOut` 3313 | 2929 `eq x23 x22` | the same as above at `j+1 = n`. `BOut`'s `take (min |tsel| |blocks|)` is `take n` (`BInv.n`). |
| `SInv (k+1)`, `SOut` | B37: 3376 and 3386 to 2794 (`x24 += 1`), then 2796 (`= 3` goes to 3395) | `sides_ok` at `s = k` by `sideFail_iff`. The head comes from `BlocksModel`'s `sideVals = some S`. The blocks come from `BOut.blocks_ok` with `|S.tsel| = |sl.tables|` (`mapM`), so `blocks.take |sl.tables| = blocks.take n`. `tree_values[side]`: 3341 tests `x24 = sp+0xf0`, an equality and not `geu`. Together with `tv.length = 3` (`TailModel.mem_tvlen`, line 209) and `k < 3`, it gives `¬ tv.length ≤ k`. |
| no-block skip | 2869 (`x22 = min(sp+0x500, blocks.len) = 0`) to 3320 | the block part is `take 0 = []`, and the rest is as above. See N2. |
| `OkOut` 3448 | B38 via `So1` 3401 | `claims_cap`: `Rest.claims` (`ClaimsAt`: `sp+0x308 = 4`). 3401 to 3435 copy `sp+0x308..` to `sp+0x3c0`, then `memcpy` 0x78 bytes to `sp+0x10 = R0.x10` (`SideHd.res`). `BusResult.claims = 0` and `Vec.cap = 0`. `no_fail`: see (b). See N1 for `So1`. |

**Coordinator's (a), counters.** `SInv`'s `k` is `x24` at 2797, both on the first entry and after the increment at 2794. `BInv`'s `j` is `x23` at 2930, both on the first entry (`x23 = 0` at 2871) and on the back-edge. `blocks_ok`'s prefix is `take j` of the blocks before the current one. `blk_*` cover the current block `b = (sideBlocks l k)[j]` (`AsForm.block`). No off-by-one at either back-edge, nor at the exits 2929 to 3313 and 2796 to 3395.

**Coordinator's (b), `no_fail` at `OkOut`.** Type-checked through lean-slot, rc 0 (scratch `review/OkNoFail.lean`): `example (h : SOut ..) : ¬ VerifyBusBalanceFail l bc t := not_vbbFail h.model.1 h.model.2.1 h.model.2.2.1 h.early h.sides_ok`. `SOut.early` matches `¬ EarlyFail` up to unfolding `Bcv.bpoint`, and `SOut.sides_ok` is `∀ k ∈ range 3, ¬ SideFailAt ..` unfolded. No separate fact is needed.

**The lemma.** `vbbFail_split` is an iff. `vbb_of_tail` is the new converse of `vbb_tail`, and the dropped disjuncts are discharged by `memRun`'s ground facts, `chk_dot` and `h0`, `h1`. So the split is faithful by proof, not by inspection. It names no machine state. Its hypotheses hold at `SOut` and at `So1` (their `SidesModel`). `EarlyFail` and `SideFailAt` are both satisfiable and both refutable (`Or.inl` scratch check). Built after the `Cut.lean` change (`.olean` time stamps). The axioms are standard.

**Capacity.** 2232 gives `ClaimsFromC` capacity 2. The first push grows it at 2474 (`GrowOneSpecT`, to 4), and the second push does not grow it. `Cl`, `Bs`, `Bp` and `Chkd` (`claims : ClaimsAt`) and `SInv` to `SOut`, `AsForm`, `Pw` and `EvCall` (`Rest.claims`) state the word `4` at `sp+0x308`. These fields already existed, and `So1.rest` keeps the word. B38 can derive `claims_cap`.

**No collateral change.** The removed lines are only two `open` lists, which were widened, and the end of one docstring. No Shared contract was touched. The map's field counts match the added fields (Fin +2, Cl/Bs/Bp +3, Chkd +4, SInv/SOut/OkOut +2, BInv/BOut +3, AsForm +6, Pw/EvCall +8).

**Twins.** Each new field has one check with the same name in the same order (`early_fields`, `side_nf`, `blk_fields`, `ok_fail_fields`). `blk_fields` follows `BlockFail`'s order. `block_fail` reads the side's forms at its start (`S.forms0`), as the Lean does. `claims_cap` peeks `res + 0`. `cut-claimscap` is caught as `OkOut: claims_cap`, and `skip-sw` is caught as `AsForm: ...,blk_coords`.

## Findings

**N1 (non-blocking, a follow-up that must land with B38). `SOutOk.lean:31`, `So1`, the hand-over 3401 to `OkOut` 3448.** `So1` carries no `early` and no `sides_ok` (nor `no_fail`), so the second half of B38 cannot derive `OkOut.no_fail` from `So1`. Failure scenario: a B38 proof from `So1` gets stuck on `no_fail` with only `So1.model`. `So1` is a local cut and is not frozen, and the defence already plans to amend it. Add `no_fail : ¬ VerifyBusBalanceFail l bc t`, derived in `sout_so1` by the scratch one-liner, or the two prefix fields. One drift: the defence says "`So1` also lacks `model`", but `So1` has `model : SidesModel ..`. What it lacks is the `verifyBusBalanceRust` run that `OkOut.model` states.

**N2 (non-blocking). The skip edge 2869 to 3320 (B32's exit into B37's range).** No frozen cut sits at 3320, and the `BOut` cut is at 3313, so the skip path cannot build `BOut`. Whatever takes over at 3320 (B32 running through to 2794, or a local cut in B37's module) must carry `early` and `sides_ok`, plus `x22 = 0` (equivalently `min |tsel| |blocks| = 0`), so that side `k`'s block disjunct is vacuous. Failure scenario: a local cut at 3320 copied from `BOut`'s machine fields without `n = 0` cannot give `sides_ok` at `k`. Note that `x11` at 3319 and 3320 differs between the two paths (stored at 2870 only on the loop path).

**N3 (non-blocking). The missing Model shape lemma behind `blk_owner` and `blk_side`** (`Cut.lean`, `AsForm`, 2937 and 2944). The code tests the current forms `fj`, while the fields speak of `fs`, as `sideFail` does, which is the faithful choice. The derivation needs `blocksTo`, that is `sideStepRust` and `List.modify`, to keep `|fj| = |fs|` and the row lengths. No such lemma is in the tree yet. Failure scenario: none in the statement. It is work that B33 has to plan for.

**N4 (non-blocking, tests). `fuzz_b2_cuts.py:24` and the `skip-sw` log.** Only `AsForm.blk_coords` is shown to discriminate. `BInv`, `BOut`, `SOut` and `OkOut` fail through the generic "reached where the Model fails" checks, and `Pw` and `EvCall` because their twins raised `TypeError`, which `_keep_reasons` now counts as a failure. No mutation shows that the `early`, `sides_ok`, `blocks_ok` or `no_fail` twins can fail on their own. Failure scenario: a twin of `no_fail` that always returns `True` passes every logged run. Suggestion: add twin-side mutations like `cut-claimscap` (for example `cut-nofail` and `cut-sidesok`, each expecting the negation), and have `skip-sw` report twin exceptions apart from field failures.

**N5 (non-blocking, wording). `Cut.lean:961`, the new docstring.** It says "the negations of the Rust-only panics checked so far". `EvaluateFail` is listed in `Defs.lean`'s first group (the Model fails and Rust panics), and `pt_mem` and `mem_len` are also excluded by Model facts. Suggest "the panics of `VerifyBusBalanceFail` checked so far".

**N6 (non-blocking, hygiene). `FailSplit.lean`.** `then_iff`, `chk_state`, `chk_dot`, `chkd_dec` and `sides_iff` are public helpers with generic names in the shared namespace, and nothing collides with them now. Consider `private` or more specific names (`then_iff` above all).

## Comparison with the defence

The defence's hand-over table matches mine edge for edge, the skip edge and the 3341 test included. It already names the `So1` amendment (N1), apart from the drift noted there. It does not mention N2's register difference at 3320, the shape lemma of N3, or the limited reach of the `skip-sw` mutation (N4). Its own scratch check of (b) matches mine.

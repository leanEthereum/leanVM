# Defence: wave 8, track B2a (MainSpecB: WHIR), batch 6

- Worktree `/home/devops/leanEthereum/leanVM-t8`, branch `formal/rv64mc-boolb-b2a6`.
- Base `2145d3d93`. Head `60f6e2c4a`. Diff `2145d3d93..60f6e2c4a`.
- One batch commit, `60f6e2c4a` (the coordinator's coarse-commit rule: each stage amended into it, tree built before each amend). The last full build (`build17.log`, `lake build …MidLevel …Fit …MidO …MerkleRowsB`) ended `Build completed successfully (5395 jobs)`, rc 0.

## Round 2 (continuation): the non-final level

Added after the first report, on the same branch:

- **R1-1 fix (reviewer):** `XB`'s budget conjunct is now `NEXT + k + gSum ≤ heapEnd` (`xb_fitG`; `xb_fit` the weaker form), kept by `gsum_keep`; the second push raises `gSum` by exactly its claim's `iwN mu q` (`MidT.p3_okB`), which `midN` set aside (`kG2`). All earlier parts re-proved against it.
- **R1-2 (reviewer):** `finish()` needs no ground tag after `verify_whir` (`lib.rs:393`, `transcript.rs:240-249`), so `PostB` needs no tag on `Ok` and `FinQ` can keep T's exit continuation.
- **`GLen`** (`Inv.lean`): `2 * glued.len ≤ aOf log_n lv`, in every join invariant from `VInvB` to `KAB`; it bounds `glued`'s capacity at its two grows (`grow_le`, `ggN`: length at most `(aOf + 2) / 2 ≤ 15`); the pushes carry `2 len ≤ aOf + 2` and `+ 4`, giving `GLen (lv + 1)` at the back edge (`F ≥ 4`). An exact count cannot be kept by an invariant of the current alphas count alone (a push needs slack); the level-start count `aOf lv` gives it.
- **`MerkleRowsB`** (`Proof/Transcript/MerkleRowsB.lean`): `merkle` with no abort and its rows' shape (`RowsOk`: as many rows as queries, each of `leaf_words` words), from `MerkleB`'s skeleton (`loop1` already carries `Shaped`); `fold_row`'s `2^F` lanes need it. `withinR` is its heap-use form. `MidG.MkW` states the rows with `.toNat` equality (`RowsOkL`), implied by `RowsOk`; the `Table` step reconciles them.
- **Mid parts** (`MidDefs`, `MidA`, `MidD`, `MidG`, `MidLoopDefs`, `MidI`, `MidO`, `MidS`, `MidT`), and **`MidLevel.level_okB`**: one whole level from the head (pc 102) to `VInvB (lv + 1)`, the exit, or the final level's code (pc 1298, `BInvB … finK`, given as a hypothesis). Values carried beside the invariants where the T ones drop them: `mu`'s spill (`sp + 0x120`), `x9 = leafN lv F`, the rounds' `F`, the subspace's `mu + 1`, `high`'s `F` and liveness, the OOD point's `mu`, the queries' and weights' `q` and liveness (`VF`). Callee W forms are local definitions naming their `Table` theorems.
- **Findings recorded:** `whir_queries`' counts are all positive (`MidD.qs_bound`, `decide +kernel` window), needed for `sample_queries`' ground tag; `read_ood`'s `a2 ≠ 0` from `mu ≥ 6` at a non-final level (`MidD.mu_six`); level 0's lanes: `reserve` costs exactly `loN W - (16W + 7)` (`MidO.rs_okB`).
- **Heartbeats** (measured, limit about 1.5x): `lvl_okB` 315008 (460000), `MidO.fr_okB` 283268 (430000), `MidT.gl1_okB` 493567 (750000), `p2_okB` 207262 (320000), `p3_okB` 719839 (1080000).
- **Not done (round 2):** the final level (`FinA` .. `FinQ`: `next_scalars(2^mu + F)`, its query loop, `sumcheck`, `vec![None; mu]`, the two `concat`s, `evaluate_basis`, the glued evaluations paid by `gSum`, `multilinear_eval`), `vloop`, `Exit`, `total`, `preB_lower`, `within`, the `Table` theorems, and 66. Obstacle: size; nothing found false. The Fin parts enter at `BInvB … finK` with `GLen` and need `VF`-like values (`high`'s replacement `folded` of `2^mu + F`, the rows, `leafN`).

Paths are relative to `formal/rv64mc/`. The only existing file changed is `README.md` (its `Proof/` B list). No statement was changed, and there is no ledger row because no function was completed.

## Summary

The brief's list item 1, the sealed per-part extension, is done. Item 2, the B twins in template order, covers 74's parts from the entry through the round loop and `Subspace::new`:

| T part | B twin | file |
| --- | --- | --- |
| `ent_ok` | `ent_okB` | `Entry` |
| `lvl_ok` | `lvl_okB` | `Level` |
| `ns_ok` | `ns_okB` | `RoundN` |
| `gc_ok` | `gc_okB` | `RoundS` |
| `mul_ok` | `mul_okB` | `RoundM` |
| `ga_ok` | `ga_okB` | `RoundM` |
| `pa_ok`, `pb_ok`, `pc_ok`, `pr_ok`, `ps_ok` | `pa_okB` .. `ps_okB` | `RoundQ` |
| `rloop` | `rloopB` | `RoundL` |
| `sn_ok` | `sn_okB` | `After` |

Not done: the Mid parts (`MidA` to `MidX`, `MidLevel`), the Fin parts (`FinA` to `FinQ`), `Exit` and `total` (item 3), and 66.

`RoundS`, `RoundM` and `RoundQ` were written by three parallel subagents against the fixed `RoundDefs`, which they did not edit. I rebuilt each file and committed it.

## Decisions

### D1. The sealed extension (`Inv.lean`)

- **What.**
  - **`CtxB`** (entry facts):
    - the stream `Placed`;
    - the ground tag;
    - `StackClaimsOk log_n` of the captures' claims (for `evaluate_basis`);
    - `Fits vwBudget`, which is `vwN log_n n (qsOf log_n r)`, with `qsOf` the `whir_queries` row.
  - **`PreB`** is `PreT ∧ CtxB`.
  - **Budget left at a level:** `remN L n lv a qs = levelsN` from `lv`, with `remN_split` into `roundsN L F + restN`, and `restN_mid`/`restN_fin` for what follows the rounds.
  - **`XB`** (irreducible, read and kept by `xb_fit`, `xb_gok`, `xb_folds`, `xb_n0`, `xb_freshA/G`, `xb_of`, `xb_keep`, `xb_frame`):
    - `NEXT + k ≤ heapEnd`;
    - every glued claim `GOk L A`;
    - `FoldsAt`: `derive_config`'s folds `foldsOf L` at `fp`;
    - `fp + 8·len ≤ N0 ≤ NEXT`;
    - `alphas`' and `glued`'s buffers at or above `N0` (`FreshN`).
  - **`XL`** (irreducible, the level's words):
    - the folds pointer at `sp + 0x80`;
    - the levels' count at `sp + 0x68`;
    - `lv` below it;
    - the rounds' capacity equal to `F`;
    - the rounds' buffer above `N0`;
    - `A0 = aOf L lv`;
    - the last level's index at `sp + 0xd8`.
  - **Join invariants:** `VInvB`, `RInvB`, `AInvB`. `RoundDefs` adds `RB` and `NInvB` .. `UInvB`; `After` adds `BInvB`.
- **Why the folds and `N0`.** No-abort needs `F = folds[lv]`:
  - `32F` fits an `isize`;
  - `F ≠ 0`;
  - the budget;
  - `mu ≥ 2` (`read_ood`'s `vars ≠ 0`, `novel_eval`'s bound);
  - the final-level budget.

  `T`'s invariants keep only the folds pointer. The contents live in the heap and must survive every later call and store. Every later allocation lies above `NEXT` after `derive_config` (`N0`). So I carry `FreshN N0` for the three buffers that 74 stores into, and `folds_store`/`folds_frame` keep the words.
- **Budget bound.** `vwN_lt` is below `2^30`, which the coordinator's corrected rule accepts (or `heapEnd - heapStart`).
- **Why the tag is outside `XB`.** It is unknown between `grind_check(7)` and the sample (`SInvB`).
- **Why not `Defs.BaseB` itself.** Every T invariant already contains `BaseM`. `XB` and the tag conjunct are `BaseB`'s two extra facts.
- **The last level's index (added mid-batch).**
  - The final-level test compares `lv` with the word at `sp + 0xd8`.
  - That word is stored from `x20` at each level's start: `x20 = levels - 1` at the entry, reloaded from `sp + 0xd8` at the back edge (template line 1375).
  - T does not track it. Without it, the B parts after the rounds cannot tell which level's budget applies.
  - `XL` and `VInvB` gained it mid-batch, at the end of each structure. The subagents were told, and none of their files broke.

### D2. The parts

- **`ent_okB`.**
  - `DcW` is `derive_config` with `PostW` and heap use `dcBudget`.
  - `cfg_folds` turns `ConfigResultAt` into `FoldsAt`, `fp + 8·len ≤ NEXT`, the queries' count, and `qsOf`'s length.
  - `VInvB 0` holds with `N0 := NEXT` after `derive_config`, budget `vwN - dcBudget = remN … 0 0` (`vwN_eq`), and `x20 = levels - 1`.
- **`lvl_okB`.** `fold_words`: `F ∈ {4,5,6}` kills the `handle_error` (`32F` too large), `F = 0` and `32F = 0` branches. `alloc`'s null return is killed by `NEXT ≥ 2^28`. `alloc(32F)` costs `roundsN`'s `32F + 7`.
- **The rounds** (`ns_okB` .. `ps_okB`):
  - the round head's budget `(F - r)·rcN + rest` splits as `nsN 4 + (rk + gaN)` (`rk_head`);
  - `next_scalars(4)`'s exact length kills `gc_ok`'s four `panic_bounds_check` branches;
  - the samples restore the tag;
  - the `alphas` grow at capacity `A0 + r < L` costs at most `gaN L` (`grow_le`);
  - the push raises the alphas count, and `GOk` is monotone in it;
  - `ps_okB` reaches `RInvB (r + 1)` or, when `r + 1 = F`, `AInvB`.
- **`sn_okB`.**
  - `fold_sum`: `aOf + F + 2 ≤ L`, from `sum_foldsOf` and `16 ≤ L`, which is `adm` on `LvW`'s `QueriesOk`.
  - So `mu = L - (A0 + F)` is the word `log_n - alphas.len()` (`hmu`).
  - `restOf = snN mu + aftK` (`rest_split`).
  - The final branch is taken exactly at `lv + 1 = levels`, with budget `finK`; otherwise `midK`.

### D3. Satisfiability (`Fit.lean`, the coordinator's new rule)

- **Result.** `vwN_lt`: for `16 ≤ L ≤ 30`, `1 ≤ r ≤ 4` and `n ≤ 512` (`MAX_STACKED_CLAIMS`, `lib.rs:141`), `vwN L n (qsOf L r) < 2^30`.
- **How.**
  - `decide +kernel` over the 60 shapes at `n = 512`, in under 2 s;
  - `vwN_mono` (in `n`) for the rest.
- **Values.** `#eval` gave about 4.98 MB at `L = 16` and 7.68 MB at `L = 30` (rate 1, `n = 1000`).
- **No compounding.** Every term is a closed form in the level's sizes; no callee charge depends on the heap used so far.
- **Pin.** `[propext, Quot.sound]`.

## Heartbeats

One raise: `lvl_okB`.

- `#count_heartbeats in` on a scratch copy reported `Used 303857` before the `x20` change and `Used 306494` after it.
- The limit is `460000` (1.50x), with a reason comment.

The subagents report no raise.

## Evidence

- `lean-slot.sh --timeout 3500 lake build Rv64mc.Proof.Whir.VerifyWhirB.RoundL Rv64mc.Proof.Whir.VerifyWhirB.After Rv64mc.Proof.Whir.VerifyWhirB.Fit` gave `Build completed successfully (5337 jobs)`, rc 0, with no warning from these modules (log `runW8b2a6/build7.log`).
- Earlier builds before each commit: `build1` to `build6`, `b_*.log`, all rc 0.
- `grep` finds no `sorry`, `native_decide`, `admit`, `bv_decide`, `implemented_by` or `axiom` in `VerifyWhirB/`.
- No line is over 120 characters and there are no en- or em-dashes (python check).
- The parts are lemmas toward 74's contract, not `Table` theorems, so they carry no pins. `vwN_lt` is pinned.

## Pre and Post (call sites)

No new contract of a function, so there is no `sites2.py` table. The callee contracts used (the W forms):

| callee | form | where it is defined |
| --- | --- | --- |
| `derive_config` | `DcW` | `Entry` |
| `alloc` | `AlW` | `Level` |
| `next_scalars` | `NsW` | `RoundN` |
| `grind_check` | `GcW` | `RoundS` |
| `sample` | `SaW` | `RoundM` |
| `E::mul` | `RingCoefficientsB.MulW` | reused |
| `grow_one<E>` | `GoW` | `RoundM` |
| `Subspace::new` | `SnW` | `After` |

Each is the form of its `Table` W theorem (`deriveConfigBFW`, `allocW`, `nextScalarsWE`, `grindCheckW`, `sampleW`, `eMulW`, `growOneEW`, `subspaceNewW`). Their preconditions are discharged in the parts:

- `Ground`: from the tag conjunct;
- `StreamPlaced`: `sp_base` with `CtxB.sp`;
- `Fits`: `xb_fit` and the budget split.

## Not done

- **Mid parts** (`MidA` .. `MidX`, `MidLevel`, about 4000 T lines). Their entry is `BInvB … midK`. Next, in order:
  1. Split `midS` term by term like `rk_head`.
  2. `read_ood`'s `a2 ≠ 0` from `mu ≥ 6` at a non-final level: `fold_sum` at `lv + 1`, plus the later fold `4`.
  3. The two glued pushes need `GOk`:
     - `fold_start = A0 + F`;
     - point length `mu`, from `ReadOodB.PostB`;
     - `message_log = mu`.

     `gluedB_push`/`gluedB_grown` in `Defs` apply to the buffer; `xb_of` rebuilds `XB`.
  4. `le_ok`'s back edge to `VInvB (lv + 1)`. `x20` is reloaded from `sp + 0xd8` (template line 1375), which `XL` gives.
- **Fin parts** (`FinA` .. `FinQ`), entry `BInvB … finK`; then `Exit` and `total`, `preB_lower`, `within`, `Table`, and 66.
- **Obstacle.** Size. Nothing was found false.
- **Open interface question.** If 66's or `walk`'s `transcript.finish()` needs the ground tag after an `Ok`, 74's `PostB` must say so. The `Err` exits use T's exit continuation (`BaseM` only), which carries no tag; the `Ok` path at `FinQ` would need a separate continuation.

## Where to look hardest

1. **`XB`'s folds and `N0`.** Every store into a 74-owned heap buffer must be at or above `N0`:
   - `alphas`: `xb_freshA`, re-proved after the grow in `ga_okB`;
   - rounds: `XL`'s `FreshN`, set in `lvl_okB` from `alloc`'s block `≥ NEXT ≥ N0`;
   - `glued`: `xb_freshG`, not yet re-proved at a glued grow (Mid).
2. **`sn_okB`'s final-level test.** `hcv` relates `ofNat lv = ofNat (len - 1)` to `lv = len - 1` using `len ≤ 6`. The branch-to-budget matching is in the last `by_cases`.
3. **`ent_okB`'s `x20`.** `m1.getMem (top - 328) - 1 = ofNat (len - 1)`, from `cfg_folds`' queries' count, with `len ≥ 2`.
4. **`RoundQ`'s `xb_frame5` and `rb_six`.** The subagent wrote them because `rb_keep` asks agreement on the two length words that the pushes rewrite. `pa_okB` takes `alphas`' room beside `GInvB`; `ga_okB` supplies it, and `rloopB` composes them.
5. **`Fit`.** The `decide +kernel` table covers the tabulated shapes only. Outside them `derive_config` returns `Err` and no level runs, so `levelsN` is not spent.

# Batch 7: the final level, 74 closed, 66 with no abort

- Branch `formal/rv64mc-boolb-b2a6`, base `60f6e2c4a`, head `d6ab89f35`. Diff `60f6e2c4a..d6ab89f35`.
- Commits: `782dc6658` (74 with no abort: final level, loop, entry, `Table`), `d6ab89f35` (66 with no abort).
- Last build: `lake build Rv64mc.Table.BoolB2a7 Rv64mc.Proof.Whir.VerifyWhirB Rv64mc.Proof.Whir.VerifyStackedOpeningB` gave `Build completed successfully (6320 jobs)`, rc 0, no warning from these modules (`runW8b2a7/build6.log`). Every commit was preceded by a build with rc 0 (`build1.log`, `build5.log`).
- Run directory: `scratchpad/runW8b2a7/` (agent brief `AGENT_BRIEF.md`, the final level's steps `fin_steps.txt`, logs).

## D1. The final level's invariants (`VerifyWhirB/FinDefs`)

- **What.** Twins `Fi1B` .. `Fi4B`, `FQB`, `FL1B` .. `FL3B`, `FCB`, `FK1B`, `FK2B`, `Fc1B`, `Fc2B`, `GLB`, `Fc3B` of T's `F1Inv` .. `Fc3Inv`, `GLInv`: each the T invariant, `RB` at `F` alphas with the budget left (until `evaluate_basis`), the tag where known, and values: `FVB` (`mu`'s word, the subspace's `mu + 1` roots and inverses, the rounds' `F`), `X25` (`x25 = 2^mu`, set at step 652, read at steps 850 and 853), `x18 = lv` (from `Fi3B` to the loop: `lanes_of`'s `x11`), `FdB` (the folded scalars' count word `2^mu + F` and buffer live), `ChB` (the challenges' length word `mu` and buffer live), `RowsF` (the rows' lengths at the current memory), `N0 ≤ N` in `FL1B` (`fold_row` writes a heap buffer above `N`; the folds lie below `N0`).
- **Why.** Each value is read by a later callee's B precondition: `novel_eval`'s `c ≤ 2^(mu+1)` (`cN_le`: the final fold is `4`, `mu ≥ 2`) and both slices `Placed`; `fold_row`'s `vecLen lanes = 2^F`; `Subspace::at`'s budget (`saN_eq`); `multilinear_eval`'s `x12 = 2^mu`, `x14 = mu` and both `Placed`; the slice checks at steps 797 (`folds[0] = 6 ≤ log_n`), 825 (`fold_start ≤ A ≤ log_n` by `GOk`), 850 (`2^mu ≤ 2^mu + F`) dead.
- **Budget.** `finK_eq`: `finK = nsN c + fA`, then `fS`, `fM`, `fQ n` (`n` queries left; `fQ_succ` splits a query into `loN W + fL n`, `fL = saN + fV`, `fV = neN + fQ n`), `finT = feoN + scN + catN + catN + ebN + mleN` in call order (`fK1`, `fK2`, `fC1`, `fC2`).
- **The glued loop (`GBud`).** After `evaluate_basis`, `XB` (at `mleN mu`) gives way to `GBud … d X`: `NEXT + mleN mu + gSum(all) ≤ heapEnd + gSum(d)`, `d` claims evaluated (`gbud_of_xb` at `d = 0`). At claim `d` (`x22 = ptr + 80 d`), `gSum (d+1) = gSum d + gwN claim_d` and `gSum_mono` give `Fits gwBudget` (`f15_okB`); the call raises `NEXT` by at most `gwN`, so `GBud (d+1)`. At the loop's exit (`d = glen`), `NEXT + mleN mu ≤ heapEnd`. `GOk` of every claim and `gSum` are kept by `gl_keep`/`gsum_keep_le` (the glued buffer is live, every callee writes only its slot or fresh blocks).
- **Fixed against the agents' reports** (two gaps found, both added mid-batch, FinDefs rebuilt, agents told): `x18 = lv` in `Fi3B`..`FL3B`; `N0 ≤ N` in `FL1B`.
- **The captures' claims** (`sc_base`): `StackClaimsOk` at any later memory from the entry's (each claim's weight's 64 bytes owned, apart from the transcript and the root, `CapT`/`CapAway`), for `evaluate_basis`' `PreB`.

## D2. The parts and their composition

| T | B | file | author |
| --- | --- | --- | --- |
| `f1_ok` .. `f4_ok` | `f1_okB` .. `f4_okB` | `FinAB` | agent A |
| `f5_ok` .. `f9_ok`, `fqloop` | `f5_okB` .. `f9_okB`, `fqloopB` | `FinEB` | agent B |
| `f10_ok` .. `f14_ok` | `f10_okB` .. `f14_okB` | `FinKB` | agent C |
| `f15_ok`, `f16_ok`, `gloop`, `f17_ok` | `f15_okB`, `f16_okB`, `gloopB`, `f17_okB` | `FinPB` | me |
| `fin7` | `fin7B` | `Fin` | me |
| `vloop` | `vloopB` | `Loop` | me |
| `total` | `total_of` (prologue, `ent_okB`, `vloopB`, `exit_ok`), `total` | `Total`, `VerifyWhirB` | me |

- The three agents worked against the fixed `FinDefs` and the statements of `AGENT_BRIEF.md`; their only extra hypotheses are `hCB` (stream `Placed`, claims) and `hlast` (`lv + 1 = levels`, from `fin_last` in `fin7B`). I renamed two helper clashes in `FinKB` (`fvb_keepK`, `live_of_vecTK`).
- **Exit.** The `Ok` exit keeps T's continuation (`exit_ok` with `BaseM`): review R1-2, `finish()` reads no sponge.
- **`preB_lower`, `within` (`Lower`).** Every object `PreB` names is allocated before the entry or on the stack: `TranscriptAtT.lower` (stream `Placed` from `CtxB.sp`), `OpeningsT.lower`, the root on the stack, `capT_lower` (`EvaluateBasisB.weightT_lower`, `OwnSliceB.lower`). `CtxB` is unchanged by the lowering but `Fits`.

## D3. Satisfiability

- **74.** `vwBudget_lt` (`Lower`): with at most `512` stacked claims, `vwBudget < 2^23` (`vwN_lt` tightened from `2^30` to `2^23`, same `decide +kernel` table; the maximum is 6399325): `vwN_lt` where `whir_queries` answers; else `qsOf = []`, `levelsN … [] = 0`, `vwN = dcBudget`. Its `Fits` is part of 66's (`svBudget`'s `rest66`), whose caller is `walk` (42). Pinned in `BoolB2a7`.
- **66.** `svBudget_lt`: with at most `512` claims, `svBudget < 2^24`, below `heapEnd - heapStart = 0x58000000` (review R1-1: the earlier `2^31` exceeded the heap). Pinned in `BoolB2a7`. Past `512` claims the function returns `Err(29)` before `powers`, `rest66 = 0`, and the budget is `64 n + 142`, more than the binary uses (`reserve(n)` does not grow there): `PreB` is stricter than the binary for large `n`, so `walk` (42) owes a bound on the claim count, recorded after the ledger's table.
- No compounding: every term is a closed form in sizes (`Defs`, `FinDefs`).

## D4. 66 (`VerifyStackedOpeningB`)

- **`PreB`**: `PreT`; the stream `Placed`; `n ≤ 512 → StackClaimsOk log_n claims n`; `Fits svBudget`; the claims `Placed` (for `preB_lower`'s `SliceN`). `svBudget = (16 n + 7) + ((3 n + 8) 16 + 7) + rest66`, `rest66 = pwN n + vwN log_n n qs` when `n ≤ 512`.
- **Call sites** (`sites2.py verify_stacked_opening`: one, `walk` 42; not yet B). Who discharges each conjunct there is owed by `walk`'s B proof: the stream `Placed` (from `walk`'s own `PreB`), `StackClaimsOk` (the stacked claims built by `walk`), the claims `Placed` (a heap `Vec`), `Fits`.
- **74's `CtxB` at step 88** (`midBB`): `sp` by `sp_base66`; `gr` from `sample`'s `SampleB.PostB` (`sample` needs no tag), kept by `powers` (writes its slot and fresh blocks), the three captures' stores and `dot`; `sc` by `sc_base66` with the captures' words `regs.x14`, `regs.x15`; `fit` from `PInvB`'s heap left, `dot` spending none.
- Parts: `midAB` (`sample`, `powers`), `midBB` (`dot`, 74's `specB` sealed as `CallVB`), `loopB` (the copy loop keeps `NEXT`), `total`.

## Heartbeats (measured with `#count_heartbeats` on scratch copies, set at about 1.5x)

- `FinAB.f4_okB`: 243120 (365000), agent A.
- `VerifyStackedOpeningB/Loop.loopB`: 717981 (1080000). T's `loop` runs at the default; the B invariant's extra conjunct beside `LInv`/`MInv` at the three exits costs the elaboration.
- `VerifyStackedOpeningB.total`: 416332 (620000); T's is at 300000.

## Evidence

- `lake build` of the three top modules, rc 0, `Build completed successfully (6320 jobs)`.
- `#guard_msgs` pins in `Table/BoolB2a7.lean`: `merkleRowsW`, `digestFromHalvesW`, `verifyWhirB`, `verifyWhirW`, `verifyStackedOpeningB`, `verifyStackedOpeningW`, `vwBudget_lt`, `svBudget_lt` (with `whitespace := lax`, its message wrapped to keep lines within 120), all `[propext, Classical.choice, Quot.sound]`; `VerifyWhirB.total` and `VerifyStackedOpeningB.total` pinned beside them.
- No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by` in the new files (grep); no line over 120 characters, no U+2013/U+2014 (python check); existing files changed: `README.md`, `notes/total-status.md` (two rows appended at the end of "No-abort contracts").
- New `Table` helpers: `merkleRowsW` (`MerkleRowsB.totalR`/`withinR` at the image, `RowsOk` to `RowsOkL` by `.toNat`), `digestFromHalvesW` (`HoldsT.within` at budget `0`: the digest's bytes owned, so `Placed`), `within` at `e₀.lowerHeap h` by the existing `Env.lowerHeap_lowerHeap` (`Proof/Runtime/RaiseB`).

## Not done

- `walk` (42), 66's caller, with no abort (not in this batch's list).
- The `Table` theorems for 74 and 66 hold at every `e₀.lowerHeap h` (with `e₀`'s heap end `0x78000000`), because `derive_config`'s value (`BoolB2a.deriveConfigBFW`) holds only there; the image's `env` is `e₀.lowerHeap 0x78000000` in substance, which the caller instantiates.

## Where to look hardest

1. `GBud` and `f15_okB`/`f16_okB`: the held-back evaluation budgets released one claim at a time.
2. `FinDefs`' `X25` and `x18` through every call (callee-saved) and the agents' `f5`..`f9` (rows at the current memory, `N0 ≤ N`).
3. `Lower.preB_lower` and `VerifyStackedOpeningB.preB_lower`: the root and the claims' windows at the lowered heap end.
4. `midBB`'s `CtxB.gr`: `sample`'s tag through `powers`, the stores and `dot`.

## Round 2 (review R1)

- R1-1: `vwN_lt` and `vwBudget_lt` below `2^23`, `svBudget_lt` below `2^24`; ledger rows and D3 corrected.
- R1-2: `svBudget_lt` pinned in `BoolB2a7`.
- R1-3: `walk`'s obligations for 66's `PreB` and the claim-count bound recorded after the ledger's table.
- R1-4: `64 n + 142`.
- R1-5: `FinAB` heartbeat comment says "exceeds".
- R1-6: `lowerHeap_twice` dropped for `Env.lowerHeap_lowerHeap`.
- Build: `lake build Rv64mc.Table.BoolB2a7 Rv64mc.Proof.Whir.VerifyWhirB Rv64mc.Proof.Whir.VerifyStackedOpeningB Rv64mc.Proof.Whir.VerifyWhirB.Fit`, rc 0, `Build completed successfully (6320 jobs)` (`runW8b2a7/build8.log`).

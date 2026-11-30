# Defence: wave 8 track B3b, batch 1 (MainSpecB: `walk`'s prerequisites)

- Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-boolb-b3b`.
- Base `3fe21e2f5`; fast-forwarded to `7f9d74895` (`formal/rv64mc-safety`, the B3a and P6f merges, on the coordinator's note, a plain merge with no conflict); head `ca70b7e3e`. Diff range of my work: `7f9d74895..ca70b7e3e`.
- Commits:
  - `700cc6e8f feat(formal): rv64mc table_sumcheck rows' shape with no abort, vkB below 2^30 (wave 8 track B3b items 1, 3)`
  - `ca70b7e3e feat(formal): rv64mc walk's non-allocating callees keep NEXT (wave 8 track B3b item 2)`
- Files (new): `Rv64mc/Proof/Bus/TableSumcheckBL.lean`, `Rv64mc/Proof/Bus/TableSumcheckBL/{Ret,Loop,Fn}.lean`, `Rv64mc/Proof/Keccak/VerifyKeccakB/Fit.lean`, `Rv64mc/Proof/WalkB/KeepsNext.lean`, `Rv64mc/Table/BoolB3b.lean`. Edited: `README.md` (`Proof/` bullet, `Table/` list), `notes/total-status.md` (nine rows at the end of the no-abort table), `notes/walk-obligations.md` (three bullets in "No abort").

## Item 1: `table_sumcheck` (54) rows' shape

### D1. `RowsLen` by a third run over `TableSumcheckB`, reusing every part up to the terminal check

- **What.** `TableSumcheckB.RowsLen env regs m m'`: unless `sret` holds `Err`, `vecLen sret = min (nT) (nH)` and `RowsX env regs m m' (vecPtr sret) (min nT nH)` (row `j`'s values vector of `wOf (opN regs m j)` = `TABLE_WIDTHS[opcode]` elements, its buffer `Placed`). `specL := HoldsT (PreB) (PostB ∧ RowsLen) Out` (no stop), `totalL`, `withinL` (budget `tsBudget`). `PreB` is `TableSumcheckB.PreB` unchanged.
- **Why.** `TableSumcheckB`'s rows' loop and terminal loop already carry `RowsX` and `n = min nT nH` (`S312B`, `S481B`, `L6B`, `S349B`, `S427B`); only `SFB` (the terminal check) and `PostKB` drop them. So I restated only the parts from the terminal check on, over `SFL := SFB ∧ RowsX ∧ n = min` and `PostKL := PostKB ∧ RowsLen`: `ret_okL`, `ok928_okL`, `fin_okL`, `err_okL`, `err473_okL` (`Ret.lean`), `te_okL`, `l6L`, `z630_okL`, `z481_okL`, `z312_okL` (`Loop.lean`), `tail_okL`, `keptL`, `totalL` (`TableSumcheckBL.lean`). Every other part (`ent_okB`, `pt_okB`, `w_okB`, `rows_okB`, `mid_okB`, `ta_okB`, `z481_toB`, `z312_toB`) is reused as it is. The `Err` paths (`err_okL`, `err473_okL`, `fin_okL`'s `Err` branch) give `RowsLen` vacuously (`sret`'s word `-1`). `ok928_okL`: `Ok(rows)` stores capacity, pointer `RP` and length `n` (`RH`'s slots) into `sret`; `vecLen` is `ofNat n`, `n ≤ nT < 2^64`; `RowsX` survives the three stores because `sret` is at or above the stack top and the rows' headers below `NEXT ≤ heapEnd ≤ stackLimit` (`rowsX_keep`). `te_okL`: the pass's exit to the terminal check now also keeps `RowsX` across `dot` and `E::mul` (`rowsX_keep` twice, as its loop-back branch already did). `z630_okL`: the two exits to 914 and 928 store nothing, so `RowsX` holds as at entry.
- **Claims.** Budget `tsBudget`, the same as `TableSumcheckB`'s, below `2^30` at the image's shape (`ts_lt`: `e < 64`, `t ≤ 6`, `f ≤ 3`), part of `walk`'s `Fits` (B3a plan P2, row `table_sumcheck`). No heartbeat raised.

### D2. Points by length: `RowsPt` from the functional contract (coordinator's note 2)

- **What.** `RowsPt tables heights regs m'`: unless `Err`, `vecLen sret = min |tables| |heights|` and for `j` below it, row `j`'s point vector has `heights.getD j 0` elements and its values `(tables.getD j default).width`. `specLF e₀ h := ∀ ghosts, HoldsT (e₀.lowerHeap h) (PreB (lowered) ∧ TableSumcheckW.PreB e₀ …) ((PostL ∧ NEXT ≤ NEXT + tsBudget) ∧ TableSumcheckW.PostF e₀ … ∧ RowsPt …) Out`. `combineL` builds it from `withinL` at `e₀.lowerHeap h` and `TableSumcheckW.FnTB e₀` by `HoldsT.of_holds_lower` (the pattern of `DeriveConfigB.combine`), the functional precondition read at `e₀` (so its `hpre` is a projection plus `Windows.raise`). `BoolB3b.tableSumcheckLF` instantiates it at every `env.lowerHeap h` for `env.heapEnd = 0x78000000`.
- **Why.** The point lengths are not carried by any `TableSumcheckB` invariant (`RowsX` is values only), and adding them would mean restating the rows' loop and every terminal-loop part. The coordinator suggested the functional route: `TableSumcheck.Post` puts the mirror's rows at `sret` (`ResultEvaluationsAt`), and a Model lemma gives their lengths. `rows_returns`: `Returns (Model.tableSumcheckRust …) (Forall₂ (fun r th => r.1.length = th.2 ∧ r.2.length = th.1.width) rows (tables.zip heights))`, from `VerifyLayerW.sumcheck_length` (the point has `heights.foldl max 0` coordinates), `le_foldl_max` (each height at most that), `List.length_take`, `Model.Returns.nextScalars`, and a generic `returns_mapM`. `rowsPt_of_post` reads `VecAt`'s `len_eq`, `ptr_eq` and `EvaluationsAt`'s two `EVecAt`s (`evec_len`, lengths below `2^63` by `cap_lt`).
- **Claims.** `RowsPt` is stated over the functional ghosts (`tables`, `heights`); `walk` maps them to its layout by `PreR` (it owes `PreR` anyway for the functional contract). The values' widths come twice (`RowsLen` in memory terms over `opN`, `RowsPt` over `TableRust.width`): `RowsLen` serves a no-abort proof with no functional precondition (`tableSumcheckLW`).

### Pre at the call site, Post users

- `sites2.py table_sumcheck`: one site, `Verifier/Walk 402` (template label; `walk`'s step 568 in B3a's numbering). `PreB` is exactly `TableSumcheckB`'s (owed by `walk`, note after the no-abort table, unchanged). `specLF` adds `TableSumcheckW.PreB e₀` (`PreF ∧ Bounds`), already a `walk` functional obligation (`notes/walk-obligations.md`, functional bullet for 54). Recorded in `walk-obligations.md`, "No abort".
- Post users (planned, `walk` not written): the bound at `evaluations[OP_KECCAK]` (row count 6 = `min 6 6`), `values[40..65]` (the Keccak row's values `TABLE_WIDTHS[5] = 92 ≥ 65`, from `RowsLen` or `RowsPt`), the S5 column-claims loop's per-row and per-value `NEXT` bounds (point lengths from `RowsPt`, value lengths from either), `verify_keccak`'s point (any length).

## Item 2: budget-0, `NEXT`-kept theorems for 43, 56, 57, 50, 67, 68, 69, 70

- **What.** `BoolB3b.transcriptNewW`, `digestHalvesW`, `committedW`, `grindingBitsW`, `finishW`, `dropVecStackClaimW`, `dropVecVecFormW`, `dropLayoutW`, each `HoldsT.within (B := fun _ _ => 0)` over the contract `WalkT6.walk` calls the function by (`TranscriptT3.transcriptNew`, `WalkT.hvSafe`, `WalkT.cmSafe`, `TranscriptT.grindingBits`, `WalkT.finishSafe`, `RuntimeT.dropVecStackClaim`, `VecT.dropVecVecForm`, `VecT6c.dropLayout`), each already with no stopping set. `WalkB/KeepsNext.lean` gives the lowering lemmas (`within`'s `hpre` at `env.lowerHeap NEXT`) and `HoldsT.pre_mono`.
- **Why, per precondition.** `True` (50, 68): nothing. `BufT` (69): reads only `NEXT` (`Live`), the same at the lowered `env`, `exact`. `HvSafePre` (56), `DropLayoutT.PreT` (70): the one window is of an `Owned` object, `Placed` by `placed_of_owned` (below `NEXT`, or at or above `sp ≥ stackLimit`), lowered by `InWin.lower`; the `BufT`s read only `NEXT`. `Transcript::new` (43): its two windows are of owned objects; the stream's buffer window (`ProofT`'s `StreamWin`) is not owned, so `TnPreB` adds it `Placed` (the stream decoded by `main`, the fact `TranscriptOkB.StreamPlaced` states for a transcript). `committed` (57) and `finish` (67): their objects are not owned in `CmPre`/`FinPre`, so `CmPreB` (the placements slice and the slot `Placed`) and `FinPreB` (the transcript and its proof `Placed`). No partial `WithNext` contract was needed: every precondition lowers once `Placed` is added.
- **Claims.** Budget `0`, literally, below `2^30` trivially. No heartbeat raised.
- **Pre at the call sites** (`walk` only; `sites2.py committed`: `Walk 609, 704`; `finish`: `Walk`): the additions are owed by `walk`, recorded in `walk-obligations.md`: the placements are the layout's `Vec<Placement>` buffer (heap, below `NEXT`), the slot and the transcript are `walk`'s frame (on the stack), the proof is `main`'s stack local, the stream was decoded by `main` before `walk`.
- **Post users.** `walk`'s cut invariants `NEXT ≤ NEXT₀ + c_k` (B3a plan P2): these callees contribute `0`.

## Item 3: `vkB n d < 2^30`

- **What.** `VerifyKeccakB.vkB_le : n ≤ 27 → d ≤ 12 → vkB n d ≤ 20888844` and `vkB_lt : … < 2^30`, in `VerifyKeccakB/Fit.lean`.
- **Why.** `k_vals` gives `vkB n d = 2904384 + 1328 n + d · vlB n` and `VerifyLayerB.c_vals` `vlB n = 1439476 + 2083 n`; `d · vlB n ≤ 12 · 1495717` by `Nat.mul_le_mul`, the product generalized before `omega` (the closed-sum pitfall). `20888844 = vkB 27 12` (B3a's figure). Stated for `d ≤ 12`, not only `d = 12`, since `walk` checks `8 < depth ≤ 12`.
- **Claims.** Axioms `[propext, Quot.sound]`. Part of `walk`'s `Fits` (`verify_keccak` at 1080, `n = log_steps - 3 ≤ 27` from `log_steps ≤ 30`).

## Evidence

```
$ campaign/scripts/lean-slot.sh --timeout 2900 lake build Rv64mc.Table.BoolB3b Rv64mc.Proof.Keccak.VerifyKeccakB.Fit > b2.log; echo rc=$?
rc=0          (grep for errors and for warnings from my modules: none)
$ campaign/scripts/lean-slot.sh --timeout 2900 lake build Rv64mc.Table.BoolB3b Rv64mc.Proof.WalkB.KeepsNext > b3.log; echo rc=$?
rc=0          (same grep: none)
```

Pins `[propext, Classical.choice, Quot.sound]` on `ok928_okL`, `fin_okL`, `err_okL`, `err473_okL`, `te_okL`, `z630_okL`, `z481_okL`, `z312_okL`, `totalL`, `withinL`, `rowsPt_of_post`, `combineL`, `tnPreB_lower` and the eleven `Table` theorems `BoolB3b.tableSumcheckL`, `tableSumcheckLW`, `tableSumcheckLF`, `transcriptNewW`, `digestHalvesW`, `committedW`, `grindingBitsW`, `finishW`, `dropVecStackClaimW`, `dropVecVecFormW`, `dropLayoutW`; `[propext, Quot.sound]` on `vkB_lt`. No `sorry`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`; no option raised; lines at most 120 characters (character count) and no en or em dash in the new files. Open hypotheses of the `Table` theorems: `tableSumcheckL`/`LW` as `BoolB2c4.tableSumcheckB` (hnext, clmul, keccak tables, three data references); `tableSumcheckLF` adds `hend` (for `BusP8P6f.tableSumcheckF`), which is why it is stated at every `env.lowerHeap h`; `transcriptNewW` keccak tables; the rest none.

## Not done

- **Item 4, `extend_desugared` (64) with no abort: not started.** Stopped after items 1 to 3 for context. What it needs (from reading `ExtendDesugaredT`, `ExtendDesugaredWT`, `OnStackB`, `DoReserveB`): a port of `ExtendDesugaredWT.total` (one loop, `LInvW`/`PInvW`, about 400 lines) with `on_stack`'s `OnStackB.specB` (per claim `ColOk` and `Fits osBudget`, `osBudget = 400 ((stack_log - variables) + point length) + 2300`, read from the claim and the layout below `NEXT`, so fixed across the loop) and `do_reserve`'s `DoReserveB` (`GrowPreB`, `Fits gaBudget`, `gaBudget` reading the current capacity). The budget must not compound: state it as `k · osMax + gaTotal`, with `osMax` a bound over the claims (each claim's `variables ≤ stack_log`, `OnStackBound`) and `gaTotal` the sum of the doublings' blocks up to the final capacity, at most `(2 · (len + k) + 8) · 80 + 7` per growth with `CapBound`; each loop invariant carries `NEXT ≤ NEXT₀ + j · osMax + growth so far`. The post must also give `StackClaimsOk stack_log` for the pushed claims and their count (for 66), which `ExtendDesugaredWT.specW`'s `WeightT` gives partly. Estimated one worker batch.
- `RowsPt` is over the functional ghosts, not over `hN`/`opN`: `walk` maps them by `PreR` (`UsizesAt` for the heights, `TableAt` for the opcodes).

## Where to look hardest

- `ok928_okL`: `RowsLen`'s `vecLen` is `n` (`r16`) with `n = min nT nH` from `SFL`, and the rewrite of `vecPtr` to `RP` after `rowsX_keep` (`rw [← r8, hnm] at h`).
- `te_okL`: `hRX2` is now computed in `all_goals`, used by both exits.
- `rows_returns`: the do-block's shape (`TM.sumcheck` bind, `mapM`, `whenChecked`, `pure`), and `rowsPt_of_post`'s `none` branch (the `Err` tag `-1` at offset `0`).
- `committedW`, `finishW`: whether `walk` can discharge `CmPreB`'s and `FinPreB`'s `Placed` (the placements a heap `Vec` of the layout, the slot and transcript in `walk`'s frame, the proof `main`'s local).

# Batch 2: `extend_desugared` (64) with no abort

- Base `ca70b7e3e`, head `c4610d1d2`; diff range `ca70b7e3e..c4610d1d2`, one commit: `c4610d1d2 feat(formal): rv64mc extend_desugared with no abort (wave 8 track B3b item 4)`.
- Files (new): `Rv64mc/Proof/Bus/OnStackBL.lean`, `Rv64mc/Proof/Runtime/ExtendDesugaredB/Defs.lean`, `ExtendDesugaredB/Push.lean`, `Rv64mc/Proof/Runtime/ExtendDesugaredB.lean`, `Rv64mc/Table/BoolB3b2.lean`. Edited: `README.md` (`Proof/` bullet, `Table/` list), `notes/total-status.md` (two rows at the end of the no-abort table, one note after it), `notes/walk-obligations.md` (one bullet in "No abort").

## D1. A second no-abort contract of `on_stack` (130): `OnStackBL.specL`

- **What.** `PreL := PreT ∧ ColOk ∧ Fits osBudgetL`, `osBudgetL := if tag &&& 1 = 0 then 0 else 400 lenC + 2300` (`plAt c l m` the placement's address, `lenC` the word difference `stack_log - variables` plus the point's length; `osBudget = 400 lenC + 2300` by `rfl`, `osBudget_eq`). `PostL := PostT ∧ LenL`, `LenL`: the slot's tag `2^63` (`Some(Eq)`) gives the placement's tag low bit set and `vecLen (a0 + 8) = lenC`. `totalL`, `preL_lower`, `withinL`; `Table/BoolB3b2.onStackL`, `onStackLW`.
- **Why.** `OnStackB.PreB` asks `Fits osBudget` for every claim, and `osBudget` reads the placement's `variables` word even where the placement is `None` (tag `0`, template instruction 15 tests `tag & 1`), where that word is unspecified: no caller can bound it there. And `OnStackT.PostT` drops `stack_point`'s length, which `StackClaimsOk` needs. `finL` is `OnStackT.fin` with a hypothesis `hlen` (the tag bit and the length at `stack_point`'s return), the length read back through the three stores at `a0 + 64`, `a0 + 72`, `a0` (the executor splits `PostL` into `PostT`'s goal and `LenL`'s). `tailL` passes `StackPointT.PostT`'s length (`hret1_22`) and `hlen` at the call's registers. `totalL`: on the `Some` branch the branch hypothesis `hc` reads the tag through the three saves; `k0 0`, `k0 8` read the tag and `variables` words back to `m` (as `OnStackB.totalB` did for `variables`), `osBudgetL`'s `if` is reduced by `htag`, and `stBudget` at the call is `400 lenC + 2300`.
- **Claims.** No heartbeat raised (`lean-check` 7.5 s).

## D2. `ExtendDesugaredB.specB`: precondition and the budget that does not compound

- **What.** `PreB := PreW ∧ ClaimsOk ∧ PlAway ∧ Fits edBudget`.
  - `ClaimOk c l m`: `m[c + 24] < m[l + 112]` (the column below the placements' count, `OnStackB.ColOk`'s words), and if the placement's tag has its low bit set, `variables ≤ stack_log` and the claim's point length `= variables` (both `toNat`). `ClaimsOk`: at every claim `48 j` from the cursor (`PreW`'s quantifier shape; `pts_of` gives the cursor form).
  - `PlAway`: the placements (`24` bytes each) `Away` from the vector (header and buffer), so the loop reads them as at the entry (`hpko`, as `hko`/`hlko` for the claims and the layout).
  - `edBudget := K osMax(stack_log) + gSum(2 (len + K) + 8)`, `K = nClaims`, `osMax n = 400 n + 2300`, `gSum c = 120 c c + 607 c`.
- **Why the budget is right and does not compound.** Per claim `osBudgetL ≤ osMax n` (`osB_le`: `0` on `None`; on `Some`, `lenC = (n - var) + var = n` by `ClaimOk`, `BitVec.toNat_sub_of_le`). A growth: `do_reserve_and_handle` is called only when full (`len = cap = c`, branch `hc`), with `x11 = len`, `x12 = 1`, `x14 = 80`, so `gaBudget = (3 c + 9) 80 + 7 = 240 c + 727 = gSum (c + 1) - gSum c` (`ga_eq`, `gSum_succ`); the new capacity is `≥ c + 1` (`hcap1`) and `≤ max(2 c, c + 1, 8) ≤ 2 len' + 8` (`CapBound`, `hret1_23`). So the growths' total is at most `gSum cap' - gSum cap₀`, and `cap'` is the entry's or at most `2 len + 8 ≤ 2 (len₀ + K) + 8` (`gSum_cap`). Every term is a function of the entry state (the claims' count, the layout's `stack_log`, the entry length); no charge is bounded by heap used so far.
- **Loop invariant `XB env a n m M j jl`.** `NEXT M + gSum cap₀ ≤ NEXT m + j osMax n + gSum cap_M`; `len_M ≤ len₀ + jl`; `cap_M = cap₀ ∨ cap_M ≤ 2 len_M + 8`; `SC n a m → SC n a M`. `LInvB k`: `XB (K - k) (K - k)`; `PInvB k`: `XB (K - k) (K - k - 1)`, `k + 1 ≤ K`, and the slot's point `stack_log` long when it is `Eq`. All hidden as `True → …` from the executor.
- **Discharges.** `on_stack`'s `Fits`: `fit_os_xb` (`fit_os` with `gSum_cap`). `do_reserve`'s `Fits`: `fit_ga` (`hfit`, `len_le`); its `(2 cap + len + 1 + 8) 80 < 2^63`: `cap_small` (`gSum G ≤ heapEnd < 2^64` forces `G < 2^40`). Across `on_stack`: `xb_os` (header kept by `kh`, `SC` by `sc_keep` with everything below `NEXT` kept). Across a push: `xb_grow` (growth) or `xb_room`; `None`: `xb_mono`. `SC` across a push: `sc_push` (the old elements moved by `do_reserve_and_handle`'s words `hG1`, the new one at `q + 80 n` from the slot by `memcpy`), packaged with `ex_push` as `exsc_push`. At the end (`k = 0`): the count `len ≤ len₀ + K` and `SC` from `XB`.
- **`edBudget_lt`**: `K ≤ 512`, `len₀ ≤ 1`, `stack_log ≤ 30` give `edBudget ≤ 512 · 14300 + gSum 1034 = 7321600 + 128926358 < 2^30` (`edB_lt`; closed constants by `rfl` on `osMax 30` and `gSum 1034`, the sum by `Nat.add_le_add`). It is part of `walk`'s `Fits` (B3a's plan, row `extend_desugared`: `walk` has at most `1 + 158` stacked claims before the call's `K ≤ 158`; `512` is stated to cover 66's bound too).

## D3. `PostB` and what 66 needs

- **What.** `PostB := PostW ∧ len' ≤ len + nClaims ∧ (SC (stackLog) a m → SC (stackLog) a m')`, `SC n a M := StackClaimsOk n (vecPtr M a) (vecLen M a) M`.
- **Why.** 66's `PreB` asks `StackClaimsOk log_n` of all stacked claims when at most `512`. `walk` calls 64 on `vec![ringswitch]` (one `PlacedRing(QKECCAK)` claim) and then pushes `Eq(ood_point)`: it owes `WeightOk` of the ring claim at the entry (`variables ≤ stack_log`, its point `variables` long) and gets every pushed `Eq` claim's from `LenL` and `ClaimOk`. The count bound gives `≤ 1 + K + 1`.
- **Implication form.** `SC` is carried as an implication from the entry (as `Ex`'s `H0 → Elems`), so the contract asks nothing of the entry's elements.

## Pre at the call site, Post users

- `sites2.py extendDesugaredFilterMapH564fde45`: one site, `Verifier/Walk 664` (`a0 = sp + 0x458`, `a1 = sp + 0x2c0`). `PreW`: as `WalkT/S8.preW_at`. `ClaimsOk`: each column claim's column is committed (`LayoutOkI`), `variables ≤ stack_log` (`OnStackBound.of_layoutOk`), the point `variables` long (from the claims' producers: 48's framework claims, the table claims of `RowsPt`'s heights, the public claims, Keccak's): not yet proved, recorded in `walk-obligations.md`. `PlAway`: the placements a heap `Vec` from `build_layout`, the stack claims' buffer allocated after it. `Fits`: `edBudgetLt`, part of `walk`'s `Fits`. `sites2.py onStack`: one site, `extend_desugared` 19, discharged here (`ColOk` from `ClaimOk`, `Fits` from `XB`).
- Post users: `walk`'s `verify_stacked_opening` (66) call (`StackClaimsOk`, the count `≤ 512`); `walk`'s running `NEXT` bound (`within`).

## Evidence

```
$ campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.BoolB3b2 > b5.log; echo rc=$?
rc=0          Build completed successfully (5972 jobs); warnings only Proof/Field/Reverse.lean, ESumBlockT.lean (existing)
#count_heartbeats in (scratch copies): pushB  Used 531844 heartbeats (limit 800000)
                                       loopB  Used 333855 heartbeats (limit 500000)
```

Pins `[propext, Classical.choice, Quot.sound]` on `OnStackBL.totalL`, `ExtendDesugaredB.totalB` and the five `Table` theorems `BoolB3b2.onStackL`, `onStackLW`, `extendStackWeightsB`, `extendStackWeightsW`, `edBudgetLt`. No `sorry`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`; lines at most 120 characters; no em or en dash in the new files or the edited notes. Open hypothesis of every `Table` theorem: `hnext` only (`edBudgetLt` none).

## Not done

- `walk`'s discharge of `ClaimsOk` (the point-length fact `point.len() = variables` for every column claim is a property of the claims' producers not stated anywhere yet), `PlAway`, and the ring claim's `WeightOk` at the entry: recorded, not proved.
- `pushB` and `loopB` raise `maxHeartbeats` (measured above); no attempt to split them.

## Where to look hardest

- `OnStackBL.osBudgetL`'s branch against the template's test (`x13 = m[pl] & 1`, `beq x13 0` to `None`, instruction 15), and `LenL`'s length `lenC` against `StackPointT.PostT`'s `x14 + (x15 - x11)` at the call (`tailL`'s `hlen`, `totalL`'s `Nat.add_comm`).
- `XB`'s first conjunct and `xb_grow`: the growth's charge `240 c + 727` equals `gaBudget` only with `cap = len = c` (`hc`) and `x12 = 1`; `ga_eq` is applied after `rw [← hc]` in both the `Fits` goal and `hret1_24`.
- `ClaimOk`'s second conjunct is conditional on the tag's low bit, matching `osBudgetL`; on `None` nothing is asked of `variables`.
- An `omega` bug met here: `nM + gm ≤ nm + a + g, g + (240 c + 727) ≤ G, … ⊢ nM + (240 c + 727) ≤ H` hits "maximum recursion depth" even in isolation; `fit_ga`, `xb_ga` use `linarith`.

## Coordinator note (review R1 of batches 1 and 2)

Clean; squash-merged. Site labels corrected in `notes/walk-obligations.md` (`table_sumcheck` at `Walk 284`, `committed` at 402 and 609, `finish` at 704); up to 160 claims before `extend_desugared`.

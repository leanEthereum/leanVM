# Defence: wave 8 track P10 (separations and `FormsIdxOk` for `walk`'s S4 and S5)

- Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p10`.
- Base `0c83deea8`, head 4485bdf01, diff range `0c83deea8..4485bdf01`.
- Commits: `950d8a8e6` (item 1, `FormsIdxOk`), `1300dd9e1` (48's separation), `7f6dfcf4b` (54's fresh rows, `next_scalars`' fresh vector), `4485bdf01` (ledger, README, walk obligations).

## D1. `FormsIdxOk` (`Rv64mc/Proof/Bus/BusBalW/FormsIdx.lean`)

- **What.** `RowsIdx W forms` (row `k`'s forms read only the first `W k` columns), `BlocksIdx W bs`; `vbb_fromFw` (a `some` run of `Model.verifyBusBalanceRust` has its value from `fromFw` at some head values, share and bytecode point, by `vbb_run` and the `StateT` bind lemma); `sideRust_rowsIdx`, `sidesRun_rowsIdx`, `formsRowsIdx` (the forms start as `replicate (replicate {})`, empty terms, and change only by `FormIdxGlue.rowsIdxOk_foldl_sideStep`); `formsIdx_of_idxBound` (from `BusBalW.IdxBound` of the three sides: every index below `2^64`); `formsRowsIdx_of_built` (on a `build_layout` result, row `k` reads only table `k`'s width, by `FormIdxGlue.buildLayoutRust_idxOk`); `formsIdxOk` (P8's `WalkW.FormsIdxOk` statement, word for word as a theorem: `buildLayoutRust … = some l → (verifyBusBalanceRust l bc).run t = some (bus, t') → ∀ fs ∈ bus.forms, ∀ f ∈ fs, ∀ tm ∈ f.terms, ∀ k ∈ tm.1, k < 2 ^ 64`); `bounds_of_built` (`TableSumcheckW.Bounds l.tableLogHeights bus.forms` from that and the heights' bound, P8's `heights_lt`, taken as a hypothesis so as not to duplicate it on this branch).
- **Why.** P8's defence: `S4W` needs 54's `Bounds`, whose forms half had no lemma. The existing Model lemmas in `FormIdxGlue` (`formIdxOk_addScaled`, `formIdxOk_blockForm`, `rowsIdxOk_foldl_sideStep`) already proved the per-step facts for the no-abort track; only the run's decomposition and the side loop's induction were missing.
- **Claims.** No hypothesis beyond the two `some`s; no Model statement changed. The `W k`-per-row form (`formsRowsIdx_of_built`) is stronger than asked (each row reads only its own table's columns), at no cost.
- **Evidence.** `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Bus.BusBalW.FormsIdx`: rc 0, no warning from the module; axioms pinned `[propext, Classical.choice, Quot.sound]` for `formsIdx_of_idxBound`, `formsIdxOk`, `bounds_of_built`.
- **Users.** `walk`'s `S4W` (P8's `S4Model`): `Bounds` for `TableSumcheckW.FnTB`'s `PreB` at template step 568 (label 284), from `GhOk`'s `buildLayoutRust … = some g.layout` and `BusOk`'s `some` run. Recorded in `notes/walk-obligations.md` (the 54 bullet now names the lemma).

## F1. Finding: the separations are not derivable from the existing posts

The brief proposed deriving them from the existing posts plus freshness. They are not: (a) the bus claims' points and the claims' buffer are both allocated inside 48, and no post orders them (`ClaimsFresh` places the buffer above the entry's `NEXT` and apart from the forms only; `ColumnClaimAt` gives the points `Live`, an upper bound); (b) 54's `RowsT` makes the rows' array fresh but each row's `VecT`s give only `Live`, and no cut of `TableSumcheckT`/`B`/`BP` carries a lower bound. A lower bound on a pointer word written inside the call needs the parts that write it re-run. So both were re-run (as the brief's fallback), on the no-abort pipelines that already carried the claims (B2c8) and the rows (B3e). Also: `next_scalars` (44) had no contract saying its vector is fresh; `NextScalarsF` adds it (a total contract, `NextScalarsT`'s exit, loop, first call re-run).

## D2. 48: the claims' points apart from the claims' buffer (`Proof/Bus/BusBalBS/`, `Table/BusP8P10a`)

- **What.** `specBS := HoldsT (BusBalB.PreB) (PostBC ∧ PostS) BusBalT.Out` (no abort), with
  `PtA M c q cap := cap = 0 ∨ (vecLen M c).toNat = 0 ∨ (vecPtr M c).toNat + 16 * (vecLen M c).toNat ≤ q.toNat ∨ q.toNat + 48 * cap ≤ (vecPtr M c).toNat`,
  `SepAt M a n := ∀ j, j < n → PtA M (vecPtr M a + BitVec.ofNat 64 (48 * j)) (vecPtr M a) (vecCap M a).toNat`,
  `PostS regs m' := m'.getMem (regs .x10) ≠ -1 → SepAt m' (regs .x10) (vecLen m' (regs .x10)).toNat`.
  `FnTS := ∀ l bc t, HoldsT (BusBalB.PreB ∧ BusBalW.PreB l bc t) (PostBS ∧ BusBalW.PostF l bc t) BusBalT.Out` (`fnTS`, `HoldsT.and_both` of `specBS` (Stop `False`) and `BusBalW.FnTB` (AbortStop)). At the image: `partAIS`, `verifyBusBalanceBS`, `verifyBusBalanceWS` (heap at most `bbB`), `verifyBusBalanceFS`.
- **How.** Parts B, C and the error paths are B2c8's generic `PartBG`, `PartCG`, `errG` with `J := JCl ∧ SP top 4` (`keepJ_and`, `keepJ_SP`: `SP` reads only the header and the claims' words). Part A re-runs `ACl1`..`ACl2e`: across `From` and `grow_one` every older point is below `NEXT` and the new buffer fresh after (`ptA_below`, `sp_grown`); a point the closure allocates without a grow is fresh (`cc_sealedS` exposes `ClaimPostT`'s `Fresh`) above the live buffer (`bufEnd`, `ptA_above`); the stores copy the temporary's point words and keep the cap word (`st3_*`, `st4_*`). `pe_okG` is `pe_okC` over any `KeepJ`. Part D re-runs `okBC` with the cap word copied (`ok_clCap`).
- **Pre at the call** (`sites2.py verifyBusBalance`: one site, `Walk` 133, `a0 = sp + 0x2c0`, `a1 = sp + 0x200`, `a2 = sp + 0x98`): `BusBalB.PreB` as for `BoolB2c8.verifyBusBalanceWC` (the no-abort bullets of `walk-obligations.md`, `Fits bbB` with `bbB < 2^30`, `BusBalB.bbB_lt`, part of `WalkB`'s budget); `BusBalW.PreB` as for `verifyBusBalanceF` (P8's `sealed48W`). Recorded in `notes/walk-obligations.md`.
- **Post users.** `walk`'s `S5W` (P8's `Sep5`, the bus claims' `CCs` under writes into the buffer's spare capacity); `PostBC`, `PostF` as before (`P48B`, `P48W`).
- **Evidence.** `lake build Rv64mc.Table.BusP8P10a` rc 0 (fork A, log `a_b8.log`); final build below. No heartbeat raised.

## D3. 54: the rows' inner buffers fresh (`Proof/Bus/TableSumcheckBF/`, `Proof/Transcript/NextScalarsF`, `Table/BusP8P10b`)

- **What.** `HF env m M a := (vecLen M a).toNat = 0 ∨ env.Fresh m M (vecPtr M a) (16 * (vecLen M a).toNat)`;
  `FrX env m M RP n := ∀ j, j < n → HF env m M (RP + BitVec.ofNat 64 (48 * j)) ∧ HF env m M (RP + BitVec.ofNat 64 (48 * j) + 24#64)`;
  `RowsFresh env regs m m' := m'.getMem (regs .x10) ≠ -1 → FrX env m m' (vecPtr m' (regs .x10)) (vecLen m' (regs .x10)).toNat`.
  `BF.specF := HoldsT (TableSumcheckB.PreB) (TableSumcheckB.PostP ∧ RowsFresh) TableSumcheckT.Out`; `BF.FnTF := ∀ tables heights forms cps fps eqp target t, HoldsT (TableSumcheckB.PreB ∧ TableSumcheckW.PreB …) (BF.PostF ∧ TableSumcheckW.PostF …) TableSumcheckT.Out` (`fnTF_of`, `and_both` with `TableSumcheckW.FnTB`). `NextScalarsF.specF`: `NextScalarsT.specT` with `FreshOk` (unless `Err`, capacity `0` or pointer at or above the entry's `NEXT`). At the image: `nextScalarsF`, `tableSumcheckBF`, `tableSumcheckBFW` (with `tsBudget`, from `BoolB3e.tableSumcheckPW`), `tableSumcheckFF`.
- **How.** `TableSumcheckBP` re-run in namespace `TableSumcheckB.BF` (`RowsXP` shadowed by `RowsXP ∧ FrX`); the point copy's lower bound from `alloc` in `Rows.ra_okP`, the values' from `NextScalarsF` combined with `NsW` (`ns_sealF`) in `Push.rb2_okP`; the terminal loop carries `FrX` by keep lemmas mirroring `PtX`'s.
- **Pre at the call** (`Walk` 284, `a0 = sp + 0x2c0`): `TableSumcheckB.PreB` as for `BoolB3e.tableSumcheckPW` (`tsBudget` below `2^30`, `BoolB3e.tsLt`); `TableSumcheckW.PreB`: `PreF` and `Bounds` (`bounds_of_built`, D1).
- **Post users.** `walk`'s `S5W`: the rows' `SliceArgs` kept under writes into the bus claims' buffer (live at 54's entry, so below `NEXT m`) and the buffers the loop grows (above `NEXT m'`).
- **Heartbeats** (measured, `#count_heartbeats in` on scratch copies): `Mid1.ta_okP` 239407 (limit 360000 as `BP`'s, 1.50x); `Push.rb2_okP` 298104 (limit 450000, 1.51x; `BP`'s copy has 440000). Both with reason comments; numbers in commit `7f6dfcf4b`.
- **Limit.** The image theorems need `hend` (`alloc`/`reserve`'s total contracts in `nextScalarsF`), so `specF` is not stated at `env.lowerHeap`; the heap bound comes from `BoolB3e`'s contract by `and_both`.

## Evidence (final)

`cd formal/rv64mc && campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Bus.BusBalW.FormsIdx Rv64mc.Table.BusP8P10a Rv64mc.Table.BusP8P10b`: rc 0, "Build completed successfully (8354 jobs)", no warning from the new modules. Every `Table` theorem pinned `[propext, Classical.choice, Quot.sound]`. No sorry, axiom, native_decide, bv_decide, implemented_by; no dashes; lines at most 120 characters. No existing file changed but README and `notes/`. No new budget: `bbB` and `tsBudget` are the existing ones, below `2^30` (`bbB_lt`, `tsLt`). No post here is one-directional; no `scope-completeness.md` row.

## Not done

- `walk`'s `S4W`, `S5W` themselves (P8's track): the contracts are ready; `Sep5` (P8's `F285s`) still has to be derived at `walk`'s cuts from `PostS`, `RowsFresh`, `ClaimsFresh` and `Live`.
- No windowed (`HoldsW`) forms of `FnTS`, `FnTF`; they follow by `holds_abort_code` as for the others.
- `bounds_of_built` takes the heights' bound as a hypothesis (P8's `heights_lt`, not on this branch).

## Where to look hardest

- 48's part A no-grow step (`A2a`/`A2c`: `ptA_above (X := M)` with `bufEnd`), and `PtA` on the point's `16 len` extent (what `ColumnClaimAt`/`CCs` read), not its capacity.
- 54's `Push.rb2_okP` `hv` (capacity-0 case refuted by `len ≤ cap` and width at least 1) and `Rows.ra_okP`'s lower bound; the `BF` namespace shadowing of `RowsXP` and the invariants.
- `NextScalarsF`'s `FreshOk` re-run.
- Copied docstrings inside `BusBalBS`'s part A theorems still read "with the claims".


# Defence: wave 8, track B1e (MainSpecB: layout), batch 19: `build_layout` (45) with no abort

- Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-boolb-b1e19`.
- Base `7b1c986ac`. Head `d489445c8`. Diff range `7b1c986ac..d489445c8`.
- Commits:
  - `669e75949` the loop invariants (item 1);
  - `9c9a494fc` the outer loop (`OuterTnB`);
  - `8abc3d510` the parts before the outer loop;
  - `9221e3d81` the parts after it;
  - `cb2c7a1a9` `total`, `preB_lower`, `within` over the template;
  - `d489445c8` the `Table` theorems, the ledger row, the note, the README.

Paths are relative to `formal/rv64mc/`. The parts were written by four parallel worker agents (A: `OuterA`, C: `OuterC`, L: `OuterL`, H: `Heights`/`Tables`), then two more (P: `Mid`/`Place`, T: `Total`) and X (`Table/BoolB1e19`), all against statements and invariants I fixed first (`BuildLayoutInvB`, `PostInv`, `OuterE`). All agents finished before this report.

## Summary

| item | what | where |
| --- | --- | --- |
| 1 | join invariants of the outer and inner loops: `OInB`, `S484B`, `TBB`, `IIB`, `P208B`, `MSB` = the T invariants plus `TMod` (tables' Model flushes at `tables`' return) and `XS` (NEXT within the prefix, three capacities within `capB`, three lengths within the Model's prefix sums); prefixes `pA`, `pB`, `pC`, `pC_add`; `tab_src`, `srcs_budget`, `et_le`, `rs_le`, `cc_len`, `col_cost` | `Proof/Layout/BuildLayoutInvB` |
| 2 | B copies of all of `BuildLayoutT`'s `hstop` parts (and the callee-free ones, which must carry `NEXT` too), `OuterTnB` by `outer_okB` | `Proof/Layout/BuildLayoutB/{OuterA,OuterC,OuterL,OuterE,Heights,Tables,Mid,Place,PostInv}` |
| 3 | `total`, `preB_lower`, `within`; `Table` theorems `buildLayoutB`, `buildLayoutW`; ledger row 45; note on what `walk` owes | `Proof/Layout/BuildLayoutB/Total`, `Table/BoolB1e19` |

Axiom pins `[propext, Classical.choice, Quot.sound]` on `BuildLayoutInvB.srcs_budget`, `pa_okB`, `pb_okB`, `pc_okB`, `outer_okB`, `tb_okB`, `rows_loopB`, `hd_okB`, `al_okB`, `rs_okB`, `hl_loopB`, `mid_okB`, `place_okB`, `total`, `preB_lower`, `within`, and the seven theorems of `BoolB1e19` (`buildLayoutB`, `buildLayoutW`, helpers). No heartbeat raise anywhere.

## D1. The invariants (`BuildLayoutInvB`)

- **What.** Each `…B` invariant copies its T body and adds `TMod env MT B` (∀ table `i < 6`, `FlushesIn` of `Model.tablesRust[i].flushes` at `MT`) and `XS env top N cP cQ cC lP lQ lC M`. Stage values: at table `k`'s head `N1 + outerB k`, caps `capB k`, lengths `pre pushL k`, `pre pullL k`, `pre countN k`; after push `pA k` with push at `k + 1`; after pull `pB k`; in the inner loop `pC k + j cntCol`, every cap `capB (k + 1)`, `n = countN[k]`; at label 208 `outerB (k + 1)`; after the loop `MSB`: `NEXT ≤ N1 + outerB 6`.
- **Why MT inside the existential.** `OIn` hides `MT`, `B`; `TMod` is about them, so it sits inside the same `∃`.
- **Model numbers.** `pushL = pullL = [5,5,3,5,5,28]` (`pushL_eq`, `pullL_eq` by `decide +kernel` against `Model.tablesRust`), `cc_eq : countColumnsRust.map length = countN`, `pre_le : ∀ k < 6, pre … (k+1) ≤ 51/51/45` (so `len + cnt ≤ 56` at every reserve).
- **`tab_src`.** At `M` with `TF env MT B M` and `TMod`: `srcsB M (vecPtr M v) (vecLen M v) = pushC[k]` (pull: `pullC[k]`) and the lengths `pushL[k]`, `pullL[k]`. Through `srcs_budget`: `HeldIn` at `MT` gives `CoordsIn lo hi` with `hi ≤ NEXT MT`; `Kb (NEXT MT) MT M` (`TF`) keeps it (`coordsIn_move`), then `CloneFormsBudB.srcB_eq`. Note: `CloneFormsBudB.srcsB_eq` takes one `lo hi` for all sources, `HeldIn` gives one per source, hence the per-source `src_one`.
- **Closed sums.** `et_le`, `rs_le` go through `rsv_arith` over variables; `pC_add` generalizes atoms before `omega`.

## D2. The parts (item 2)

- **Outer loop.** `pa_okB`, `pb_okB` (A): `et_sealedB` with `EtPreB`/`EtPostB` sealed; `Captured`: `[it+16] = sp+0x1a0`, `[it+24] = sp+0x148` on the stack, `[it+32]+0x48 = B+80k+72 < B+480 ≤ NEXT MT ≤ NEXT M`; `Fits etBudget` by `et_le` + `tab_src` + `pre_le` + `pA_le`/`pB_le` + `outerB_mono` + `hroom`; after: `capStep_capB`, the length from `PostKT`, the other headers by the frame (`hdr_keptB`). `pc_okB` (C): `count_columns` on the tag word `k` (`TabT`), `x11 = countN[k]` (`cc_len`); count's `reserve` with `rs_le`, cap step by `capB_step`. `in_okB`/`in_loopB` (L): per column `alloc(24)` 31, `col` 62, the clone 93 (`budget_eq` from `col`'s functional post, `col_cost`), drop 0: `cntCol = 186`; room per iteration `roomB` from `col_le`. `pe_okB`, `ob_okB`, `outer_okB` (me): `XS.setlen` for count's length store.
- **Before the loop** (H): `rows_loopB`, `hd_okB` (NEXT = entry), `al_okB` (+55, null branch refuted by `AllocPost` and `next_ge`), `rs_okB` (+ `hB 6`), `hl_loopB`, `tb_okB` (+ `tB`; `TMod` from `TablesFl`; `XS` at the empty vectors by `xs_init`).
- **After the loop** (P): `mid_okB` (keccak_shape 0; `column_kappas` `ckB` with its functional post: kappas' length `nK = 158` by `PostInv.kapsOf_len`; `stack` `stB` at `x12 = nK`; the offsets' length `nK` from `StackT.PostT`'s `ClonePostT`), `sh_okRB` (next 0, `alloc(96)` 103, `handle_error` refuted), `pl_loopB` (at most `nK` growths, each at a full buffer `d < nK`, `gaBudget ≤ plG`), `place_okB`. `next`'s `RoomB` from `LX` (offsets `nK`, count `d`, slice end below `NEXT`).
- **Why the callee-free parts are copied too.** `Mem`'s `Frame` bounds `NEXT` only from below and lets the `NEXT` word change, so a reused T part loses the upper bound; each copy carries `NEXT ≤ …` in its continuation.
- **Two hypothesis forms differ from the T ones**, both found by the workers:
  - the drop of `Vec<Form>` is `DropNB` (post `NEXT ≤ NEXT + 0`), not `DropSpecT`, whose post `True` leaves `NEXT` unbounded (supplied by `BoolB1e9.dropVecFormN`, `HoldsT.within` budget 0);
  - `col` and `column_kappas` are taken with their functional posts (`Constant.Post ∧ FormAl`, `ColumnKappasW.PostF [0..5]`) beside the NEXT bound.
- **Aborts.** `alloc`'s null branches (to `handle_error` at 142→, 676→, and `panic_nounwind_fmt` in the inner loop) are refuted from `AllocPost`'s `NEXT ≤ result` and `Windows.next_ge`; `do_reserve`'s and `reserve`'s failures are excluded by their B contracts.

## D3. The contract (item 3)

- **What.** `BuildLayoutB.SpecB := HoldsT env p i need (PreB env) (BuildLayoutT.PostT env) BuildLayoutT.OutT`, `PreB := PreT ∧ RowsB ∧ ArgsPlaced ∧ Fits blBudget`.
- **`ArgsPlaced` is new (worker T).** `preB_lower` must lower `PreT`'s `InWin` of the bytecode (`a1`, 32 bytes) and the rows (`a3`, `8 a4` bytes); they lower only if `Placed` (below `NEXT` or on the stack), as `ExtendTrustedB.PreB`'s `Captured`.
- **Pre conjuncts at the call site.** `sites2.py buildLayout`: one site, `Verifier/Walk` 79 (`x10 = sp + 0x2c0`, `x11 = x19`, `x12 = x20`). `PreT` as `BuildLayoutT.SpecT` today; `RowsB`: `walk` passes `announced[1..1 + N_TABLES]`, six rows; `ArgsPlaced`: the bytecode `walk` borrows and the announced rows (a heap vector) are below `NEXT` (argued, owed by `walk`'s proof); `Fits blBudget`: owed by `walk`. Recorded in the note after the ledger table.
- **Post users.** `PostT` unchanged (what `walk` reads); `buildLayoutW`'s heap use `blBudget` is part of `walk`'s `Fits`.
- **Satisfiable.** Under `RowsB`, `blBudget = blBud 6 = 59210530 < 2^30` (`BoolB1eFits.buildLayoutFits`, batch 17), so with `heap_room` `Fits` holds at `NEXT = heapStart`.
- **`Table`.** `BoolB1e19.buildLayoutB`, `buildLayoutW` at every `e₀.lowerHeap h` (as `tablesBF`), hypotheses environment facts only (each already in `LayoutT7a7`/`BoolB1e18`). Helpers: `tablesFl` (third conjunct of `TablesT.PostF e₀`, `FlushesIn` by defeq at the lowered env), `colFl` (`LayoutLimbB.colBF_lower` pattern of `BoolB1e9`), `columnKappasFl` (`HoldsT.of_holds_lower` over `columnKappasF`'s `holds_abort`, `ckPreT_raise`), `dropFormNB`.

## Evidence

From `formal/rv64mc`, `LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots`:

```
timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.BoolB1e19 \
  Rv64mc.Proof.Layout.BuildLayoutB.Total Rv64mc.Proof.Layout.BuildLayoutB.OuterE Rv64mc.Proof.Layout.BuildLayoutB.Heights \
  Rv64mc.Proof.Layout.BuildLayoutB.Tables Rv64mc.Proof.Layout.BuildLayoutB.Mid Rv64mc.Proof.Layout.BuildLayoutB.Place \
  Rv64mc.Proof.Layout.BuildLayoutB.PostInv Rv64mc.Proof.Layout.BuildLayoutInvB > bfinal.log
-> rc=0, Build completed successfully (6798 jobs); no warning from these modules.
```

- Times per module (earlier builds): InvB 2.1 s, OuterA 5.1 s, OuterC 3.4 s, OuterL 11 s, OuterE 1.0 s, Tables 5.0 s, Heights 14 s, Mid 5.5 s, Place 23 s, Total 4.9 s, BoolB1e19 1.7 s.
- No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, `maxHeartbeats` in the new files (grep). No line over 120 characters (Python `len`). No U+2013 or U+2014.
- No existing file changed but `README.md` and `notes/total-status.md` (`git diff 7b1c986ac --stat`).

## Not done

- Nothing in the brief's list. Owed at the caller, not proved here: `walk`'s `RowsB`, `ArgsPlaced`, `Fits blBudget` at `Walk` 79.
- Commits: six, not one per stage; stage 2 landed in three commits (outer loop, before, after) as the workers finished.

## Where to look hardest

1. `ArgsPlaced` (D3): a new precondition conjunct; check that `walk`'s bytecode argument (`x19`) and the rows are below `NEXT` or on the stack.
2. `XS` through `extend_trusted`: the other two headers kept (`OuterA.hdr_keptB`) from the callee's frame.
3. `tab_src`/`srcs_budget`: the sources' memory at the call equal to `MT`'s below `NEXT MT`.
4. `Place.lean`'s `LX` and `pl_loopB`: the growth count and `RoomB` from the offsets' length (`StackT.PostT`'s `ClonePostT`).
5. `BoolB1e19.columnKappasFl`: the functional and no-abort posts combined at the lowered env.

## Coordinator note (review R1)

Clean; squash-merged into one commit. The bytecode argument is on `main`'s stack (not below `NEXT`); `ArgsPlaced` holds there and is needed only by `preB_lower`. `Place.lean:684` turns off `linter.unusedSimpArgs`, copied from the T `Place`.

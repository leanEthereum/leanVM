# Defence: wave 8, track B2c (MainSpecB: the bus), batch 5

- Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b2c5`.
- Base `7ec07f75d`. Head `e9eff1822`. Diff `7ec07f75d..e9eff1822`.
- Commits:
  - `e9eff1822` feat(formal): rv64mc's LayoutOkI heights and shapes, from_elem::<Vec<Form>> with no abort (160), E::sum's heap use (34)

Paths are relative to `formal/rv64mc/`. Items 1 and 2 are done, in one commit since both are small. Item 3 (`verify_bus_balance` 48) is not started as Lean; its plan is below. A sub-agent wrote `FromElemVecFormB`, `FromElemVecFormB/Parts` and `Table/BoolB2c5` against the contract I fixed. I wrote `LayoutOkI`'s additions, `fev_lt`, `srcB_empty3`, the ledger rows, the README entries and the notes.

## Summary

| # | what | where |
| --- | --- | --- |
| (54 P1) | `LayoutOkI.heights`: every table's height is the `log_rows` of one of its push blocks, proved from `buildLayoutRust`. `height_le_depth` follows: every height is at most the push stacking's depth | `Proof/Layout/LayoutOkI` (`tablesRust_push`, `busBlocksRust_heights`, `heights_of`, `LayoutOkI.height_le_depth`) |
| (48 budget) | `LayoutOkI.shape`: the blocks' coordinates and owners are `tablesRust`'s at any heights and rows. `blockShapesRust_bounds` gives the sizes they imply | `Proof/Layout/LayoutOkI` (`blockShape(s)`, `blockShapesRust`, `shapeTerms`, `busBlocksRust_shapes`, `blockShapesRust_bounds`) |
| 160 | `from_elem::<Vec<Form>>` with no abort | `Proof/Layout/FromElemVecFormB`, `FromElemVecFormB/Parts` (`fevBudget`, `PreB`, `SpecB`, `total`, `preB_lower`, `within`, `fev_lt`, `srcB_empty3`); `Table/BoolB2c5.fromElemVecFormB`, `fromElemVecFormW` |
| 34 | `E::sum` over the chain: its heap use | `Table/BoolB2c5.sumChainAnyW` |
| 48 | not done | plan below |

## Decisions

### D1. `LayoutOkI` gains two fields

- **What changed.** `LayoutOkI` (batch 4) gains two fields:
  - `heights : ∀ k (hk : k < l.tableLogHeights.length), ∃ b ∈ l.push, b.owner = k ∧ b.logRows = l.tableLogHeights[k]`;
  - `shape : blockShapes (l.push, l.pull, l.count) = blockShapesRust`.
- **Why changing a batch-4 definition is allowed.** The brief asks for the `heights` field, and the batch 4 coordinator note asked for it too. No theorem anywhere takes `LayoutOkI` as a hypothesis: `grep -rn LayoutOkI Rv64mc` outside the file is empty. Its only producer is `buildLayoutRust_okI`, whose statement is unchanged; only its proof grew.
- **How the fields are proved.**
  - `busBlocksRust`'s fold is restated over a named step, `blocksStep`, equal by `rfl`.
  - For `heights`: `push_fold` shows that the fold keeps earlier push blocks and adds each table's. `tablesRust_push` (by `decide +kernel`) shows that every table has a push flush and that the `k`-th table has opcode `k`.
  - For `shape`: `shapes_fold` shows that the shapes depend only on the tables' component of the zipped list.
- **P1 for 54.** `height_le_depth` comes from `heights` and `LayoutBounds.busLayoutOk`'s `push.blocks`. It is the Model half of `TableSumcheckB.Shape.hEq`; reading it at the heights' and the point's words in memory is `walk`'s part. The note after the no-abort table now says so.
- **Why `shape`.** 48's budget is satisfiable only through these concrete sizes (item 3's plan). `blockShapesRust_bounds` proves them by `decide +kernel`:
  - 51, 51 and 45 blocks;
  - owners below `6`;
  - at most 16 coordinates per block, at most 5 terms per coordinate, at most 2 columns per monomial;
  - at most `258` block-form terms per owner and side (`shapeTerms`: the constant plus the coordinates' terms; owner 5's push side is exactly 258).

### D2. 160 with no abort

- **Contract.**
  - `PreB := FromElemVecFormT.PreT ∧ Fits env fevBudget`.
  - `fevBudget regs m = 24 n + 7 + n * srcB m a1`, read at entry. It covers the result's block plus one clone of the element per slot. The code makes `n - 1` clones, so the budget over-counts by one; it stays linear and does not compound.
  - The post is `FromElemVecFormFreshT.PostT`, the one `BusBalT` uses.
  - Callees, each through its no-abort contract with heap use:
    - `alloc` through `StateDerivedB.AllocW`. Its size `24 n < 2^63` comes from `PreT`, and its null branch is refuted by `AllocPost`.
    - The clone through `ExtendTrustedB.CloneFormsW`. Its charge at the call is the entry's, by `ExtendTrustedBParts.formsBudget_congr`, because the element's footprint lies below `NEXT` and is kept.
    - The drop through `DropSpecT`, which has no stop.
- **Loop invariant.** `LInvB := FromElemVecFormT.LInv ∧ NEXT M + (k + 1) * srcB ≤ heapEnd`. The steps are lemmas over variables (`room_next`, `room_one`, `init_room`).
- **Satisfiability.**
  - `fev_lt : n ≤ 6 → S ≤ 2^26 → 24 n + 7 + n S < 2^30`.
  - `srcB_empty3`: the element at 48's call is `vec![Form::default(); 3]` (`from_elem::<Form>`, 159, three empty `Form`s), so `srcB = 100`.
  - `n` is `layout.tables.len() = 6`.
  - This bound is part of 48's `Fits` (751 bytes).

### D3. 34's heap use

`BusBalT.sumChainAny` is proved for every `env`, so it holds at `env.lowerHeap hE` as well. `sumChainAnyW` is `HoldsT.within` at budget `0`; the lowered precondition is the same predicate. It is stated at need `0`, as `sumChainAny` provides and `BusT7c4` already uses.

## New `Pre` conjuncts: which call-site fact discharges each

- **160** (`sites2.py vecForm_AsSpecFromElem_FromElemGlobal`): one site, `VerifyBusBalance` 427, with `a0 = sp + 0x298`, `a1 = sp + 0x2b0` (159's result) and `a2 = m[x23 + 16]` (the tables' length).
  - `PreT`: discharged as in `BusBalT.Fw`.
  - `Fits fevBudget`: owed by 48's running bound. It equals `751` there, by `srcB_empty3` with 159's post (three `Form`s of capacity 0, so length 0) and `n = 6` (`LayoutOk.tables`).
  - Not discharged in Lean yet: 48 is not no-abort.
- **34**: no new conjunct (`SumPreAny` as before).
- **`LayoutOkI`**: the new fields are proved, not assumed. They are owed to `walk` only in that `walk` must carry `LayoutOkI` from `build_layout`'s Model equation, as batch 4 already planned.

## New `Post` conjuncts: which caller uses each

- 160's `fromElemVecFormW` (`NEXT' ≤ NEXT + fevBudget`) is for 48's running bound.
- 34's `sumChainAnyW` (`NEXT` kept) is for 48's side loop.
- `height_le_depth` is for `walk`'s discharge of 54's `Shape.hEq`.
- `blockShapesRust_bounds` is for 48's budget's satisfiability.

## Evidence

```
export LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots
campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.LayoutOkI Rv64mc.Table.BoolB2c5
-> rc=0, Build completed successfully (6726 jobs)   (runW8b2c5/final.log; the tree committed as e9eff1822)
```

- **Warnings.** The only warnings in the log are the existing `Proof/Field/Reverse.lean` and `ESumBlockT` notes; none comes from the new files.
- **Per-file checks.** `lean-check.sh` (warnings as errors) gives rc 0 on `LayoutOkI` (4 s, 3.4 GB) and `FromElemVecFormB` (5 s, 4.0 GB); `Parts` was checked by the sub-agent.
- **Forbidden constructs.** `grep -nE "sorry|admit|native_decide|bv_decide|implemented_by|^axiom|maxHeartbeats"` and a search for em- and en-dashes over the four new or changed Lean files is empty.
- **Line length.** No line is over 120 characters (Python `len`).
- **Heartbeats.** No heartbeat raise.
- **Axioms.** `#guard_msgs in #print axioms` pins `[propext, Classical.choice, Quot.sound]` on:
  - `buildLayoutRust_okI`, `LayoutOkI.tables_width`, `LayoutOkI.height_le_depth`, `blockShapesRust_bounds`;
  - `FromElemVecFormB.total`, `within`;
  - `BoolB2c5.fromElemVecFormB`, `fromElemVecFormW`, `sumChainAnyW`.
- **`Table` hypotheses.** `hnext` and the `Vec<Form>` clone bounds' words (InData), both in the legend; `sumChainAnyW` has none.
- **Budget arithmetic for item 3.** `python3 runW8b2c5/me/budget48.py` prints `60336712 71601970 615621723 747560405 1073741824 True`.

## Item 3, not done: `verify_bus_balance` (48) with no abort

Not started as Lean. The obstacle is scope and one missing piece of vocabulary, not a refutation: `BusBalT` is 60 files and 12886 lines, three times `TableSumcheckT`, and its side loop cannot be ported as it stands, because `add_scaled`'s no-abort contract (`AddScaledB.SpecB`, 163) is P5's functional one, over the Model forms `f` and `os` as ghosts, with the budget `asBudget f os` a function of those Model values. `BusBalT`'s side loop carries the forms as `FormsT` (shapes only, no Model values), so neither `rv_autoT` (which skips a contract with uninstantiated ghosts) nor a budget read from memory can use it. What this batch does toward 48 is the Model half of the budget's satisfiability (`LayoutOkI.shape`, `blockShapesRust_bounds`, item 1's commit) and the plan below, sized so that the next batches can split it across four workers against fixed joins.

### What the side loop needs first (a batch of its own)

1. A ghost-free `add_scaled` contract, `AddScaledBG` as `FormEvaluateBG` (batch 2) did for `Form::evaluate`: precondition `∃ f os, AddScaledB.PreB … ∧ …`, post `∃ f', FormIn … f' ∧ f'.terms.length ≤ f.terms.length + os.length` (the Model's `addScaledRust` length bound) and the heap use `asBudget f os`, bounded by a function of the two lengths and the longest monomial (`monoBound ≤ 2` on `tablesRust`'s coordinates). Budget form for 48: `asB F O = O * (8 * 2 + 7 + (3 * (F + O) + 9) * 40 + 7)`, monotone in `F` and `O`.
2. The side loop's invariant (`BusBalT.LInv`, `SideInv`) extended with, for every owner and side, `∃ f, FormIn … f ∧ f.terms.length ≤ T(owner, side, blocks done)`, `T` the partial sums of `shapeTerms` over the blocks done (at most `258` by `blockShapesRust_bounds`), and the block form's `∃ bf, FormIn … bf ∧ bf.terms.length ≤ 1 + 5 j` after `j` coordinates.
3. The layout's coordinates as Model values in memory: `Spec.Bus.LayoutAt env m a l bc` (exists; `build_layout`'s `BuiltLayoutAt.bus`) with `LayoutOkI l`; `LayoutOkI.shape` then gives every block's coordinates' sizes.

### `PreB` (planned)

`PreB := BusBalT.PreTB ∧ Ground m tr false ∧ StreamPlaced env m tr ∧ ∃ l bc, Spec.Bus.LayoutAt env m (a1) l bc ∧ LayoutOkI l ∧ BytecodeOk ∧ Fits env bbBudget`, where

- `Ground`/`StreamPlaced`: owed by `walk`, as for 54.
- `LayoutOkI l` gives: `log_memory`, `log_bytecode ≤ 30` and the push depth's facts (`LayoutBounds.busLayoutOk`: both framework sizes at most the push depth, so `point[..log_memory]` and `point[..log_bytecode]` never fail; depth `< 64`, the `require` at 51 passes); owners below `6` and `tables.len() = 6` (`forms[owner][side]`'s bounds checks); coordinates at most `16` (`side_weights[slot]`, the weights of `1 << BUS_BITS = 16`); with `blockShapesRust_bounds` every size the budget reads.
- `BytecodeOk`: `Bytecode::evaluate`'s `PosW` (from `Bytecode::new`'s `BPos`, owed by `main` through `walk`, the note after the no-abort table) and the bytecode apart from the result and transcript (`BcApart`, already in `PreTB`).

### Budget (planned) and satisfiability

In call order (`d` the push depth `< 64`, `lm`, `lb ≤ 30`, `k = lb + 4` the bytecode point's length):

| calls | charge |
| --- | --- |
| `bus_layout` ×3 | `72 (3 + 51) + 106`, the same, `72 · 45 + 106` (150, `BusLayoutB`) |
| `samples(16)`, `sample`, `grind_check` | `64 · 16 + 160`, `0`, `0` |
| `verify_gkr_grand_products` | `gk d` (152, `GkrB.gk_lt`) |
| `next_scalars(2)`, three `next_scalar` | `nsBudget 2 = 565`, `0` |
| `try_map` (153), `from` (154) | `2 (16 lm + 7)`, `103` |
| closure 0 ×2 (155), `grow_one` ×2 (62) | `16 lm + 7`, `16 lb + 7`; `(3 cap + 9) 48 + 7 ≤ 1015` each (capacity at most `4`) |
| `sumcheck` (4 rounds, count 3) | `16 · 4 + 7 + 4 srpS 3` |
| `concat` (87), `eq_kernel` (137), `evaluate` (161) | `csBudget` at two slices of `k` in sum; `eqBudget 4`; `evBudget k` |
| framework ×2 (158), `from_elem::<Form>` (159), `from_elem::<Vec<Form>>` (160) | `55` each, `512`, `fevBudget` at `n = 6` and an element of three empty forms (`751`) |
| per side: the selectors' and shifted vectors, `eq_above` per placement (101), `grow_one` of `totals` | `16 (fw + nb) + 21`, `(fw + nb)(64 d + 160)`, at most `247` |
| per block: `constant` (162), `add_scaled` per coordinate, `add_scaled` into the form | `47`, `16 · asB (81, 5)`, `asB (258, 81)` |

At `d = 63`, `lm = lb = 30` this is at most `747560405 < 2^30` (`60336712` before the bytecode's share, `71601970` from it to the forms, `615621723` for the side loop; the computation is in `runW8b2c5/me/` of the run directory). Carried as partial sums over variables (`cA` to `cJ` across `BusBalT`'s cuts `C1Inv`, `C2Inv`, `BInv`, `LInv k`, `OInv`), each closed by small lemmas over variables (the closed-`Nat`-sum pitfall).

### Preconditions discharged inside (planned)

- 152 `GkrBV.specBV`: `Ground` after `samples(16)` and `sample` (`SamplesB.PostB`, `SampleB`); `StreamPlaced` from 48's; `Fits gk d` from the running bound with `depth < 64` from the check at 51 (the depth reloaded from `sp + 0x150` at 93/96 for the call at 99). Its `ValLen` (`len(values) = 3`) is loaded from `sp + 0x300` at 106, spilled to `sp + 0xa0` at 166 and reloaded at 786/791 before the bounds check at 812: every cut invariant from `Gk` to `OInv` carries `M.getMem (top - 1152 + 0xa0) = 3#64` (frame word, kept by every callee's frame).
- 54's `Shape` (`TableSumcheckB.PreB`): not discharged by 48 but by `walk` (54's caller); 48's post must give what `walk` passes on: the forms `FormsAt` with `FormIdxOk (TABLE_WIDTHS[owner])` (from the side loop's Model forms and `FormIdxGlue.rowsIdxOk_foldl_sideStep` with `LayoutOkI.idx`), and the point of `depth` elements (P1 through `LayoutOkI.height_le_depth`). So 48's `PostB` adds these.
- 155 `ColumnClaimB.ClaimPreB`: `ClaimPreT` as `BusBalT` and `Fits 16 len + 7`, `len` `log_memory` or `log_bytecode`.
- 158 `FrameworkB.PreB`: `LenOk` from `samples(16)` (16 elements, `SamplesB`'s length) and `next_scalars(2)` (`NextScalarsEB.LenEq`); `Fits 55`.
- 130 (`on_stack`) is not called by 48 (its caller is `extend_desugared` 64): nothing owed here.

### Split for the workers

As `BusBalT`: (a) entry to `C2Inv` (`Bl`, `Gk`, `Sc`, `Cl1`, `Cl2a` to `Cl2e`: the grind, samples, GKR with 152's preconditions, the claims with 153 to 155 and 62); (b) `C2Inv` to `LInv 0` (`Bs1`, `Bs2a`, `Bs2b`, `Fw1` to `Fw3`, `FwBase`: the bytecode's share with 85, 87, 137, 161, the framework with 158, the forms with 159 and 160); (c) the side loop (`Side*`), which needs `AddScaledBG` and the Model forms first; (d) `Ok`, `Fin`, the error paths and `total`. (a) and (b) can start against the planned `PreB` and budget; (c) only after `AddScaledBG`.

## Not done

- **Item 3, 48 with no abort.** Not started as Lean; the reasons and the full plan are in the section above.
  - Size: a 12886-line port.
  - Missing vocabulary: the side loop needs a ghost-free `add_scaled` and Model forms carried in the side loop's invariant.
  - I did not state a provisional `PreB` or budget in Lean. Doing so would freeze a statement before the parts that consume it exist, and later batches may not change it.
- **Preconditions not yet discharged.** 160's `Fits` and the use of 34's `within` are owed by 48 and are not discharged in Lean.

## Where to look hardest

1. **`LayoutOkI.heights`.** Check that the owner is `k` (`tablesRust_push`'s opcode fact) and that `height_le_depth` really is 54's P1: the heights are `l.tableLogHeights`, and the equality point is 152's point of `push depth` elements (`GkrB.PostX`).
2. **`blockShapesRust_bounds`' `258`** and whether `shapeTerms` bounds what `forms[owner][side]` accumulates. It bounds the Model's `addScaledRust` length by at most the sum of the lengths, which the plan's `AddScaledBG` must state.
3. **`fevBudget`'s `n` clones against the code's `n - 1`,** and `srcB_empty3` against 159's post (capacity 0 of each `Form`, hence length 0).
4. **The plan's budget table,** above all the side loop's `asB (258, 81)` per block and `monoBound ≤ 2`.

# Batch 6

- Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b2c5`. Base `e9eff1822`. Diff `e9eff1822..HEAD` (the head is the last commit listed in the final report; the ledger, README and this section are in it).
- Work: I wrote `AddScaledBG`, the statement layer `BusBalB/Defs`, part C's composition `PC.lean`, the final `Table` file `BoolB2c6C` and the ledger. Parts A, B, C (four workers in sequence for C: the Model invariants, the block loop, the head, the tail), D, 160's `CopyLen` and the parts' `Table` instances `BoolB2c6B` were written by sub-agents against the fixed joins, each with its own files. Each was built (`lake build`, rc 0) before its commit.

## Summary

| # | what | where |
| --- | --- | --- |
| 163 | `add_scaled` with no abort and no ghost | `Proof/Layout/AddScaledBG` (`asB`, `asBS`, `PreBG`, `PostBG`, `SpecBG`, `specBG_of`, `length_addScaled`, `mono_addScaled`, `monoBound_le`); `Table/BoolB2c6` (`addScaledBG`, `addScaledBGE`) |
| 48 | `verify_bus_balance` with no abort | `Proof/Bus/BusBalB/*` (67 files with the callee additions below, 13817 lines); `Table/BoolB2c6C.verifyBusBalanceB`, `verifyBusBalanceW` |
| 150 | `bus_layout` with no abort and its Model value | `Proof/Bus/BusLayoutBF`; `Table/BoolB2c6PA` (`busLayoutBF`, `busLayoutBFE`, `busGrindingBitsW`) |
| 160 | `from_elem::<Vec<Form>>` with the copies' lengths | `Proof/Layout/FromElemVecFormBL`; `Table/BoolB2c6L` |

## Decisions

### D1. `AddScaledBG`

- **What.** The precondition is `PreT ∧ Hide (∃ f os, Vals) ∧ Fits (asBS D)`.
  - `Vals` is `ExtraF` for some weight and regions, every monomial at most `D` long.
  - `asBS D` is `asB (self's length word) (a2) D`, with `asB F O D = O (8 D + 7 + (3 (F + O) + 9) 40 + 7)`.
- **The budget over lengths.** `asB` is over what a caller carries: lengths in memory and a monomial bound. `asBudget f os ≤ asB |f| |os| D` when `monoBound ≤ D` (`asBudget_le`), and `asB` is monotone (`asB_mono`).
- **The postcondition** is `AddScaledFreshT.PostT` (what the side loop's `FSep` needs), `NEXT` at most `asBS D` higher, and for every `ExtraF` values the result's `addScaledRust`.
- **Why `∀` in the post is the `∃` of the pre.** The values are determined by memory (`extraF_unique`, from `FormAddG.selfV_unique`, `othV_unique`, `limbs_inj`).
- **How it is built.**
  - `HoldsT.exists_ghost` over `AddScaledB`'s heap-use contract at `e₀.lowerHeap h` (`BoolB1e5.addScaledW`).
  - `HoldsT.of_holds_lower` with `AddScaledFreshT` at `e₀` (`LayoutT7c4s.addScaledFresh`, `hend`).
  - `Ghost` reads only `NEXT`, so it is the same at both ends. `PreT` is raised by `preT_raise`.
- **Sites** (`sites2.py addScaled`): `VerifyBusBalance` 725 (the block form on the stack at `sp + 0x3d0`, a coordinate's terms) and 740 (`forms[owner][side]`, the block form's terms); part C discharges `PreBG` at both with `D = 2`.

### D2. The statement layer `BusBalB/Defs`, fixed first, then corrected by the workers' findings

- **`PreB := PreTB ∧ CtxB`.** `CtxB` holds:
  - `bc` (`BcApart`), `gr` (the ground tag `0`), `sp` (the stream `Placed`);
  - `lay`: `∃ l bc, LayoutAt ∧ LayoutOkI l ∧ RowsOk l`;
  - `pos`: `Bytecode::evaluate`'s `PosW` at 48's stack top;
  - `fit`: `NEXT + bbB ≤ heapEnd`.
- **The budget is one constant**, `bbB = cA + cB + 3 cS = 70000000 + 90000000 + 3 · 230000000 = 850000000 < 2^30` (`bbB_lt`).
  - It is satisfiable. It is part of `walk`'s `Fits`; I wrote that in the note after the no-abort table.
  - The parts' actual charges:
    - A: `60539141` (`cC2_le`), `gk 63` above all.
    - B: `71609925` (`nx_cB`), `evBudget` at 34 above all.
    - C: per side `headB + 51 blkB + tailB = 213590056 ≤ cS` (`side_fit`), with `blkB = 47 + 16 asB 81 5 2 + asB 258 81 2`.
- **`PostB := PostT ∧ PostX`.** `PostX` holds unless the result is `Err`: the ground tag `0` and `FormsOut` of the result's forms (six tables, three Model forms each, `FormIdxOk (TABLE_WIDTHS[o])`). That is the forms half of 54's `Shape` (P4/P5) for `walk`.
- **The joins.** Each is `BusBalT`'s cut invariant and `TXB` (ground tag, `NEXT` within the allowance so far), plus:
  - `C2InvB` (pc 532): `ValLenW`, `DepthW`, `PtLenW`, `LayM` (the three bus layouts' Model values `BLM`), `MemLen`.
  - `LInvB0` (pc 954): the same and `LayM0` (placements below a `W` that the forms' pieces and the totals lie above), `FormsInit`, `SideX`.
  - `OInvB` (pc 1686): `FormsOut` at `sp + 0x298`.
  - `FInvB` (pc 138): `PostX`.
  - The parts take the epilogue's and the error paths' (`XInv` at `ErrPc`) continuations.
- **Corrections, each found by a worker and committed as its own fix-up.** None changes a statement outside this batch's own commits.
  1. Part C found four aborts the joins left open (commit `f060dca7b`):
     - F1, F2: the side records' lengths (`SideX`).
     - F3: pull and count blocks' `log_rows` at most the push depth. This is `RowsOk`, a new conjunct of `CtxB.lay`, true of `build_layout`'s value by `PC.buildLayoutRust_rowsOk`.
     - F4: the placements apart from the loop's writes (`LayM0`).
  2. Part A found that the pc-28 continuation needs `TXB` at `0` (commit `eee5fda98`). `PD.totalB` proves it after the prologue.
  3. Part B found that `C2InvB` lacks `memory`'s length (`MemLen`, commit `5a9427e0f`), and that 160's postcondition lacks the copies' lengths. That gave the new `FromElemVecFormBL` (`CopyLen`, commit `b7d268775`).

### D3. Callee additions

- `BusLayoutBF.SpecBF`: `bus_layout` with no abort and its Model value, `specBG_of`'s pattern. Its precondition adds `stackLimit ≤ sp`.
- `FromElemVecFormBL`: batch 5's proof re-run with `LenV` in the loop invariant. The clone's `ClonePostT` states its length; the last slot is the moved element's header.

## Preconditions discharged inside 48

- **152 (`GkrBV.specBV`).** `Ground` comes after `samples` and `sample`, the stream from `CtxB.sp`, and `Fits gk d` from `d < 64` (the push layout's Model depth). `ValLen` gives `ValLenW` after the spill at 166, and the tail refutes the panic at 940 by it.
- **54's `Shape`.** Not 48's to discharge: `PostB`'s `FormsOut` gives P4/P5 to `walk`, and P1 stays `walk`'s (note after the table).
- **155 (`ColumnClaimB.ClaimPreB`), 158 (`FrameworkB.PreB`, `LenOk` from `MemLen` and the weights' 16), 160 (`fevBudget`, `CopyLen`), 161 (`PosW`, `evBudget`).** These are discharged in parts A and B. 130 is not called by 48.
- **The panics.** All are refuted: `slice_index_fail` (A, the point's length is the push depth), and `panic_bounds_check` at 913, 917, 921, 924, 927 (C blocks) and 940 (C tail).

## New `Pre` conjuncts: which call-site fact discharges each

- **163, `PreBG`:** at 725 and 740 by part C, from its Model forms invariant (`FormsM`, `BFM`), `othV_coord` and `D = 2` (`coord_ok`).
- **48, `CtxB`:** from `walk` (`sites2.py verifyBusBalance`: one site). This is owed. The note after the no-abort table lists it: `LayoutAt` from `build_layout`'s `BuiltLayoutAt`, `LayoutOkI` (`buildLayoutRust_okI`), `RowsOk` (`buildLayoutRust_rowsOk`), `PosW` (from `Bytecode::new`'s `BPos`), the ground tag, the stream, and `Fits bbB`.

## Evidence

```
export LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots
campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.BoolB2c6C Rv64mc.Table.BoolB2c6 Rv64mc.Table.BoolB2c6L Rv64mc.Table.BoolB2c6PA
-> rc=0, Build completed successfully (7418 jobs)   (runW8b2c6/final.log)
```

- **Warnings.** The only warnings are the existing `Proof/Field/Reverse` and `ESumBlockT` module-system notes.
- **Forbidden constructs.** `grep -nE "sorry|admit|native_decide|bv_decide|implemented_by|^axiom|maxHeartbeats"` over the 67 new files is empty, and so is the search for em- and en-dashes.
- **Line length.** No line is over 120 characters (Python `len`).
- **Heartbeats.** There is no heartbeat raise in any new file, so there is nothing to measure.
- **Axioms.** Pinned on: `AddScaledBG.specBG_of`, `BoolB2c6.addScaledBG(E)`, `BusBalB.bbB_lt`, `PA.partA`, `PB.partB(M)`, `PC.partC`, `PD.totalB`, the part C lemmas, `BoolB2c6PA.*`, `BoolB2c6L.*`, `BoolB2c6B.partAI`, `partBI`, `specBOf`, `BoolB2c6C.partCI`, `verifyBusBalanceB`, `verifyBusBalanceW`. All pass with `[propext, Classical.choice, Quot.sound]`, except `PC.formsOut_of` (`[propext, Quot.sound]`).
- **`Table` hypotheses.** `hnext`, `hlo`, the keccak and clmul tables, and four InData words, all in the legend's kinds.

## Not done

- The functional half of 54's P1 (the point's length in `PostB`) is not added. `walk` owes it from the result's point and `LayoutOkI.height_le_depth`.
- No `walk` work: `CtxB` is owed by `walk`, listed in the note.
- The defence's line numbers and part C's internal invariants were not reviewed by a second agent.

## Where to look hardest

1. **The join corrections (D2.1 to D2.3).** Each changed this batch's own `Defs` after a part had started. Check that every part is proved against the final `Defs`: they all build together in `final.log`.
2. **`AddScaledBG.PostBG`'s `Hide (∀ …)`** and its use at 740: is the owner form's `lo` the one `SelfV` was carried at?
3. **The budget slack:** `cB` (90000000 against 71609925) and `cS` (230000000 against 213590056).
4. **`FormsOut` through the result's stores** (`PD.okB`, `formsAt_keep`).

## Coordinator note (review R1 of batches 5 and 6)

Clean; squash-merged into one commit, with `constBFE`'s axiom pin added. 913 is the side loop's `slice_index_fail` (refuted in `PCB8`), not a `panic_bounds_check`; the head's `dot` length assertion is also refuted. `PCInv`'s docstring names definitions in `Defs`/`PCBlk` and says `LayM` for `LayW`. What `walk` owes, with the opcode step for `FormsOut`, is in `notes/walk-obligations.md`.

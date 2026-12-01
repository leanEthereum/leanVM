# Defence: wave 8, track B1e (MainSpecB: layout), batch 1

- Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b1e`.
- Base `3f7fd4fc4`. Head `8cf6c9fed`.
- Commits:
  - `c294303c7` feat(formal): rv64mc's layout leaves with no abort, at the image
  - `7e09551a9` feat(formal): rv64mc's stacked_blocks with no abort, at the image
  - `8cf6c9fed` feat(formal): rv64mc's LayoutOk, stated against the Model

Paths are relative to `formal/rv64mc/`. Note: the brief file itself is on the main checkout (`710cb774e`), not on this base; I read it there.

## Summary

Second contracts with no abort (B0's recipe: `HoldsT` with no stop, `Fits env B` where it allocates, `Placed`/`Owned` for heap inputs, a `preB_lower`, a `within` corollary), each at the image over every `env` with open hypotheses that do not read the heap's end (no `hend`):

| idx | function | proof | budget | `Table` |
| --- | --- | --- | --- | --- |
| 49 | `Table::n_constraints` | `Proof/Layout/TableB.nConstraints_total` (opcode `< 6`) | 0 | `BoolB1e.nConstraintsB/W` |
| 177 | `Table::count_columns` | `TableB.countColumns_total`, `countColumnsWin_total` (opcode `< 6`) | 0 | `BoolB1e.countColumnsB/W`, `countColumnsWinB/W` |
| 180 | `keccak_shape` | `Proof/Layout/KeccakShapeB.total` (`6 ≤ a1`, slice `Placed`) | 0 | `BoolB1e.keccakShapeB/W` |
| 148 | `jump_constraints` | `Proof/Layout/JumpConstraintsB.total` (`14 ≤ len`, columns `Placed`) | 39 | `BoolB1e.jumpConstraintsB/W` |
| 145 | `Table::constraints` | `Proof/Layout/ConstraintsB.total` (`opcode = 4 → 14 ≤ len`) | 39 | `BoolB1e.constraintsB/W` |
| 167 | `Form::term` | `Proof/Layout/TermB.total` | 47 | `BoolB1e.termB/W` |
| 162 | `constant` | `Proof/Layout/ConstantB.total` | 47 | `BoolB1e.constantB/W` |
| 179 | `col` | `Proof/Layout/ColB.total` | 62 | `BoolB1e.colB/W` (+ `gpowW`) |
| 192 | `prod` | `Proof/Layout/ProdB.total` | 70 | `BoolB1e.prodB/W` |
| 33 | `Form::evaluate`'s `E::sum` | `Proof/Field/ESumFormB.total` (`IdxOk`) | 0 | `BoolB1e.eSumFormB/W` |
| 146 | `Form::evaluate` | `Proof/Layout/FormEvaluateB.total` (`IdxOk`) | 0 | `BoolB1e.formEvaluateB/W` |
| 174 | `stack_offsets` | `Proof/Multilinear/StackOffsetsB.total` | `8 n + 7` | `BoolB1e.stackOffsetsB/W` |
| 186 | `stacked_blocks` | `Proof/Layout/StackedBlocksB.total` | `39 + n (24 n + 79)` | `BoolB1e2.stackedBlocksB/W` (+ `qkeccakSlotW`, `isOutputLaneW`) |

Plus `Proof/Layout/LayoutOkB.lean`: `LayoutOk`, stated against the Model (item 3), not proved. Rows appended to `notes/total-status.md`'s "No-abort contracts" table; `README.md`'s `Proof/` bullet and `Table/` list updated.

## Decisions

### D1. The leaves with a table index (49, 177, 180): the index's bound in the precondition

- **What.** `TableB.OpPre := (regs .x10).toNat < 6`; `nConstraintsSpecB`, `countColumnsSpecB`, `countColumnsWinSpecB` (the last with `CountColumnsWinT.SliceIn`, the post `build_layout` loads through). `KeccakShapeB.PreB hs := (Pre hs ∧ SliceWin) ∧ 6 ≤ (regs .x11).toNat ∧ Placed slice`.
- **Why.** Each one's only abort is `panic_bounds_check` on the index. For `keccak_shape` the bound is on the register `a1`, not on `hs.length`: `Pre` gives `a1 = ofNat hs.length`, so a bound on `hs.length` would leave a list of length `2^64 + k` (wrapping) unrefuted; `a1` is what the code compares.
- **Claims.** The proofs are the total ones with hypothesis indices shifted by one (the new conjunct); `rv_autoT`'s closer refutes the abort path by itself in all four.
- **Evidence.** `campaign/scripts/lean-check.sh Rv64mc/Proof/Layout/TableB.lean` -> `time 3.41 s`, no message; `KeccakShapeB.lean` -> `time 2.53 s`, no message.

### D2. `jump_constraints`, `Table::constraints` (148, 145)

- **What.** `JumpConstraintsB.PreB := PreT ∧ 14 ≤ len ∧ Placed columns ∧ Fits 39`; `total_raw` over the precondition without `Placed`, `total` by `TContract.mono`. `ConstraintsB.PreB := PreT ∧ (opcode = 4 → 14 ≤ len) ∧ Placed columns ∧ Fits 39`.
- **Why.** `columns[V_COND = 5]`, `[W = 12]`, `[B = 13]` (`crates/verifier/src/layout.rs:296`); budget `alloc(32) + 7`. With `Placed` in the precondition `rv_autoT` timed out at 200000 heartbeats (whnf), as B1b recorded for `ESumRcBitsB`; without it the run takes 13 s. No heartbeat raised.
- **Claims.** The bounds checks and the null check close by the closer (the total proof's two `word_ok` bullets are no longer needed: the closer finds them from `14 ≤ len`). In `ConstraintsB` the one new goal is `14 ≤ len` at the jump branch, from the conditional conjunct.
- **Evidence.** `lean-check.sh Rv64mc/Proof/Layout/JumpConstraintsB.lean` -> `time 13.30 s`; the version with `Placed` in `rv_autoT`'s precondition -> `error: (deterministic) timeout at whnf, maximum number of heartbeats (200000)`. `ConstraintsB.lean` -> `time 3.94 s`.

### D3. The `Form` builders (167, 162, 179, 192)

- **What.** `TermB` (`Fits 47`: one 40-byte term, the monomial moved, not cloned), `ConstantB` (`Fits 47`, `term`'s), `ColB` (`Fits 62`: the monomial's 8-byte block, 15, and `term`'s 47), `ProdB` (`Fits 70`: 16-byte block, 23, and 47). `col`/`prod` take `alloc` with its heap use (`BoolB1a.allocW`'s shape) and `gpow` with its heap use (`BoolB1e.gpowW`: `within` of `LayoutT.gpow`, whose total contract has no stop), so `term`'s `Fits` follows from the entry's.
- **Why.** Recipe; `term`'s `TermWin`/`SretWin` pointers are `Owned` (below `NEXT` or at or above `sp`), so `preB_lower` needs no extra `Placed` (`OwnSliceB.inWin_lower`).
- **Claims.** In `ProdB` the three branches each need `term`'s `Fits` stated against that branch's `gpow` output (`hnk` with `hret4/5/6_18`); in `ColB` the closer found it from one `hnx`.
- **Evidence.** `lean-check` of `TermB` 10.95 s, `ConstantB` 2.59 s, `ColB` 4.57 s, `ProdB` 11.04 s, no message.

### D4. `Form::evaluate` and its sum (146, 33) over track P5's functional contracts

- **What.** `ESumFormB.IdxOk ts cs := ∀ j < ts.length, ∀ w ∈ ts[j].1, w.toNat < cs.length`; `ESumFormB.PreB := ESumFormWE.PreFE ∧ IdxOk`, post `ESumFormW.PostF` (the sum); `innerB` (P3's `ESumFormW.inner`, `hstop : False`, the bounds check refuted from `IdxOk` through the index's word that `TermDataE.mono` gives, kept by `owned_keeps`), `outerB` (P5's `ESumFormWE.outerE` over `innerB`), `total` (P5's `total`, indices shifted). `FormEvaluateB.PreB := FormEvaluateWE.PreF ∧ IdxOk`, post `FormEvaluateW.PostF`.
- **Why.** The brief: `Form::evaluate` over the sums; B1b left 33 open for want of the index fact. P5's functional contract already reads each index as a word of the term (`TermDataE`, the version with empty monomials unconstrained, which is what `verify_bus_balance`'s `block_form` needs), so the bounds check's failure is a contradiction with `IdxOk`; no new loop invariant was needed. The post keeps the value, so a caller gets function and no-abort from one contract.
- **Claims.** `preB_lower` holds with no extra `Placed` conjunct: the iterator, the terms, each non-empty monomial (`TermDataE.mown`) and the column are `Owned`.
- **Evidence.** `lean-check` of `ESumFormB` 7.37 s, `FormEvaluateB` 3.98 s, no message.

### D5. `stack_offsets` (174)

- **What.** `soBudget = 8 n + 7`; `PreB := PreT ∧ Fits`; `innerB`/`outerB` (the loops, `hstop : False`), `total` with `try_allocate_in` through `TryAllocateInB.TryAllocSpecZB` (weakened by `mono` to drop `TryAllocPost`, so the copied script's names stay).
- **Why.** The total proof routed the inner loop's `offsets[index]` bounds check to `AbortStop` ("never fails, but its branch is closed by `panic_bounds_check`'s contract all the same"); with no stop the closer refutes it from `IInv`'s `j + k + 1 = n` (no script change). `handle_error` is refuted by `try_allocate_in`'s `tag = 0`; its bytes bound and `Fits` come from `soBudget` and `heapEnd ≤ 0x78000000`.
- **Evidence.** `lean-check.sh Rv64mc/Proof/Multilinear/StackOffsetsB.lean` -> `time 6.52 s`, no message.

### D6. `stacked_blocks` (186): a quadratic budget, the loop carrying `HB`

- **What.** `sbCost n = 24 n + 79`, `sbBudget = 39 + n * sbCost n`; `HB c M := len ≤ c ∧ NEXT M ≤ NEXT m + 39 + len * sbCost n`; `PInvB := PInv ∧ HB (x19)`, `FInvB` (`FInv` and `NEXT` kept); `push_next`, `init_next` (the stores keep `NEXT`), `rb_eq` (`reserve`'s charge at `x10 = a`, `x11 = 1`), `fit_step`, `fit_next` (the arithmetic); `store1B`, `pushB`, `firstB`, `total`.
- **Why.** Each push may `reserve(1)` a full vector (`len = cap`), whose stated charge is `(2 len + len + 1 + 8) 8 + 7 = 24 len + 79`. `CapBound` does not force doubling (it allows `cap' ≤ len + 1`), so the number of growths is bounded only by the pushes: one charge `≤ sbCost n` per push, `len < n` pushes, hence quadratic. The heap's margin makes it harmless (`n` is the column count, about 160). `ReservePreB`'s `VecT` and size bound closed by the closer from `RV` (no sealing needed here, unlike B1a's `SpecExtendB`).
- **Claims.** The callees are taken with their heap use: `alloc` (`allocW`), `reserve` (`ReserveSpecBW`), `qkeccak_slot`, `is_output_lane` (`BoolB1e2.qkeccakSlotW`, `isOutputLaneW`, `within` of their stop-free totals). The null check after `alloc` is refuted from `AllocPost`'s block at or above `NEXT ≥ 0x10000000` (`firstB`'s `exfalso`).
- **Evidence.** `lean-check.sh Rv64mc/Proof/Layout/StackedBlocksB.lean` -> `time 8.53 s`, no message.

## New `Pre` conjuncts: which call-site fact discharges each

(`python3 campaign/scripts/sites2.py <field>`; owed by the callers' second contracts unless the caller is in this batch.)

- **49** (`nConstraints`: `TableSumcheck` 343, `Walk` 172): opcode `< 6`, a table's opcode (`tables()`'s constant opcodes `0..5`; through `LayoutOk.tables`, added in round 2, `l.tables = tablesRust`).
- **177** (`countColumns`: `BuildLayout` 259, `x10 = *(x22 + 0x48)`, a table's opcode): `< 6`, as 49.
- **180** (`keccakShape`: `BuildLayout` 319, `ColumnKappas` 24): `6 ≤ a1`, the heights' length (`LayoutBounds.heights`: `6`); the slice `Placed` (a vector built earlier in `build_layout`). At `ColumnKappas` 24: column_kappas' own precondition (item 2, not done).
- **148** (`Table::constraints` 5, tail): discharged in `ConstraintsB.total`.
- **145** (`TableSumcheck` 365, columns `*(x8 + 0x20)` the row's values, length `next_scalars(table.width())`): opcode `4` gives width `14` (`TABLE_WIDTHS[4]`), so `14 ≤ len`; the values a heap vector (`Placed`); `Fits 39`.
- **167** (`Col` 25, `Constant` 10, `Prod` 33): discharged in `ColB`, `ConstantB`, `ProdB`.
- **162** (`VerifyBusBalance` 700, `Flushes::bytecode` 27, 80), **179** (`BuildLayout` 281, `Flushes::bytecode` 85, 90, ...), **192** (`Flushes::memory_if` 22, 34, `FlushesArith` 87, ...): `Fits` of the constant budgets; the result slot is the caller's frame.
- **33** (`Form::evaluate`, tail): discharged in `FormEvaluateB.total`.
- **146** (`TableSumcheck` 420, `VerifyBusBalance` 770): P5's `PreF` as P5's defence says; `IdxOk`: every monomial index of the constraint/bus forms below the column's length (`TABLE_WIDTHS[opcode]` at 420, the padding's length at 770), a fact of the constant `tables()`: part of the `LayoutOk` plan below (the forms' column indices).
- **174** (`BusLayout` 63, `Stack` 70): `Fits 8 n + 7` from those callers' budgets.
- **186** (`Stack` 16, `a1 ← x12`, the kappas' length): `Fits 39 + n (24 n + 79)` from `stack`'s budget.

## New `Post` conjuncts: which caller uses each

- No new post conjunct: every post is the total (or P5 functional) contract's. The `...W` corollaries' `NEXT' ≤ NEXT + B` feed the callers' heap accounting (`ColB`/`ProdB` use `allocW`'s and `gpowW`'s; `StackedBlocksB` uses `allocW`'s, `ReserveSpecBW`'s, `qkeccakSlotW`'s, `isOutputLaneW`'s). `ESumFormB`/`FormEvaluateB` keep the value (`PostF`) for `table_sumcheck` and `verify_bus_balance`.

## Item 3: the plan for `LayoutOk`

Stated in `Proof/Layout/LayoutOkB.lean` (against `Model.LayoutRust`, not proved):

```
structure LayoutOk (l : LayoutRust) : Prop where
  bounds : LayoutBounds l
  columns : l.placements.length = (kappasOf l).length
  kappa : ∀ (c : ℕ) (q : PlacementRust), l.placements[c]? = some (some q) → (kappasOf l)[c]? = some q.variableCount
  vars : ∀ (c : ℕ) (q : PlacementRust), l.placements[c]? = some (some q) → q.variableCount ≤ l.stackLog
  stackLog : 16 ≤ l.stackLog ∧ l.stackLog < 64
  keccak : l.keccak = keccakShapeOf l.tableLogHeights ∧ 9 ≤ l.keccak.logSteps ∧ l.keccak.logSteps ≤ 30
  tables : l.tables = tablesRust                                                    -- round 2
  blocks : ∀ b ∈ l.push ++ l.pull ++ l.count, b.owner < 6 ∧ b.coordinates.length ≤ 16  -- round 2
```

Plan, in order:

1. **Model, Lean only** (`buildLayoutRust_ok : buildLayoutRust len lm rows = some l → rows.length = 6 → LayoutOk l`): `bounds` is `Model.buildLayoutRust_bounds`; `columns` from `List.mapM` preserving length over `kappas.zipIdx`; `kappa` from `placementRust`'s `⟨kc.1, _⟩` (both branches put the kappa as `variables`); `keccak`: `logSteps = heights[5] = max (log2Ceil rows[5]) 9 ≤ 30` (`tableLogHeights_le`); `stackLog`: `max 16 (log2Ceil total)` with `total = Σ 2^kappa` over the stacked blocks; every kappa `≤ 36` (column 4's `logSteps + slotBits`, `slotBits = 6`; the others `≤ 30`) and fewer than `2^20` columns give `total < 2^56`, so `< 64`. `vars`: a stacked column's kappa `k` contributes `2^k ≤ total`, so `k ≤ log2Ceil total ≤ stackLog`; a Keccak slot column (`placementRust`'s `qkeccakSlot` branch) has its own kappa `kc.1`, the Keccak table's height `logSteps`, and is placed in column 4's block, whose kappa `logSteps + slotBits` is at least that and is stacked, so the same bound applies. A lemma `stackOffsetsRust_log : ∀ s ∈ sizes, s ≤ (stackOffsetsRust sizes).2` over `stackPass` is the one real induction.
2. **The bus side**, `BusLayoutOk` beside it (scoping row T5's `bus_layout` facts): `depth ≥ log_memory, log_bytecode`, every block's `log_rows`, and `< 64`, from the same `stackOffsetsRust_log`.
3. **The forms**: `IdxOk` for every form of `tablesRust` (constraints and flushes) against the table's width: a `decide`/`rfl` over the constant `tablesRust` (it is a closed term), giving the index fact 146's callers owe.
4. **Memory**: `build_layout`'s second contract (45) gives `LayoutIn` of its output (P5's functional posts `FormIn`, `CoordsIn`, `stackedBlocksRust`, `columnKappasRust`, `FlushesRust.pair` combined by `HoldsT.of_holds`) with `l = buildLayoutRust …`; with step 1 the callers read `LayoutOk` off the Model value. Item 2's B contracts (column_kappas, stack, bus_layout) are prerequisites of 45's.

## Evidence (final)

```
campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.TableB Rv64mc.Proof.Layout.KeccakShapeB Rv64mc.Proof.Layout.JumpConstraintsB Rv64mc.Proof.Layout.ConstraintsB Rv64mc.Proof.Layout.TermB Rv64mc.Proof.Layout.ConstantB Rv64mc.Proof.Layout.ColB Rv64mc.Proof.Layout.ProdB Rv64mc.Proof.Field.ESumFormB Rv64mc.Proof.Layout.FormEvaluateB Rv64mc.Proof.Multilinear.StackOffsetsB Rv64mc.Proof.Layout.StackedBlocksB Rv64mc.Proof.Layout.LayoutOkB Rv64mc.Table.BoolB1e Rv64mc.Table.BoolB1e2
-> Build completed successfully (5566 jobs).
```

No warning from these modules (the only warning in the log is the pre-existing `Proof/Field/Reverse.lean` module-system note). `grep -n "sorry\|admit\|native_decide\|bv_decide\|implemented_by\|^axiom\|maxHeartbeats"` over the new files: empty. No line over 120 characters (Python `len`), no em-dash or en-dash. Every `Table` theorem (`BoolB1e` 27, `BoolB1e2` 4) and every `Proof` `total` carries `#guard_msgs in #print axioms` pinning `[propext, Classical.choice, Quot.sound]`. `git status` clean.

## Not done

- **181 `column_kappas`.** Not started (budget). Obstacle: five parts with a stop (`resv`, `zpath`, `apath`, `outer`, `total`) over 1075 lines; the outer loop must carry a heap bound per table (`reserve` of the result, charge `(2 cap + len + w + 8) 8 + 7`, plus the temporary `vec![h; w]`: `alloc` and `reserve`'s stated charge `32 w + 78`, or `try_allocate_in` for `h = 0`) and the capacity invariant `cap ≤ 2 len + 8` (kept by `CapBound`: growth only when `cap < len + w`); and the bounds checks `table_log_heights[opcode]`, `TABLE_WIDTHS[opcode]` need the tables' opcodes read through memory, `< 6` and `< heights.len`, kept across the calls (P5b's `ColumnKappasW` asks the tables apart from `sret` for exactly this). Budget about `47 + t (40 (5 + 92 t) + 1700)` for `t` tables.
- **182 `stack`.** Not started. Obstacle: its bounds checks (`kappas[column]`, `offsets[column]`) need `stacked_blocks`' content (every block `< n`), which `StackedBlocksB`'s post does not carry; P5b's `StackedBlocksW` does (functional, `AbortStop`). Combining them needs the stop-free contract's post widened by the functional one (re-proving with P5b's invariants added, or a combinator from a partial contract, which `HoldsT.within`'s proof pattern, `TContract.and_contract`, suggests).
- **150 `bus_layout`.** Not started (budget). Its aborts are `stack_offsets` (done here), the sizes' `collect`'s allocations and `split_off`'s `at ≤ len` (by construction); loops are `Total.loop`, 1031 lines.
- **`LayoutOk`'s proof**: the plan above; nothing proved.

## Where to look hardest

1. `KeccakShapeB.PreB`'s `6 ≤ (regs .x11).toNat` (on the register, not `hs.length`), and that its call sites can give it (`LayoutBounds.heights`).
2. `ESumFormB.innerB`'s refutation: that `vi` (the index read is the monomial's word) is the entry's through `owned_keeps`, and that `IdxOk` quantifies exactly the indices the loop reads (`ts[j].1`, every element).
3. `StackedBlocksB`'s `HB` through the three paths of `pushB` (skip, room, full) and `fit_step`/`fit_next`: the charge at a growth is computed with `cap = len` (`hfull`), and `len + 1 ≤ n` comes from `len ≤ c < n`.
4. `StackOffsetsB.total`'s `hta'`: `TryAllocSpecZB` weakened by `mono`; the `Err` branch closed by the post's `tag = 0` (`taTagAt a = a`).
5. `JumpConstraintsB.total_raw`'s precondition without `Placed` and `total`'s `mono` (the dropped conjunct is used only by `preB_lower`).
6. `LayoutOkB.LayoutOk`: a statement only; a field found false of `buildLayoutRust` when proving it would be a finding (I did not check `vars` for the Keccak slot columns beyond the reading in the plan).

## Round 2 (answering `review-w8b1e-R1.md`)

- **R1-1 (fixed).** `LayoutOk` gains `tables : l.tables = tablesRust` and `blocks : ∀ b ∈ l.push ++ l.pull ++ l.count, b.owner < 6 ∧ b.coordinates.length ≤ 16`. Both are true of `buildLayoutRust`: `tables` by construction; `blocks` because every block is `busBlocksRust`'s with `owner := table.opcode` (`0..5`) and its coordinates a flush's or `[col l 0]`; evaluated on `tablesRust` the largest flush has `16` coordinates (Keccak's second push and pull), the others at most `9` (probe `#eval` of each table's flushes' lengths, removed after). Forms' `IdxOk` is a fact of the constant `tablesRust`, not of the layout, so it is not a field: `tables` carries it to a caller (batch 2's item 4). The module docstring and bullet 49 above now say where the opcode fact comes from.
- **R1-2 (fixed).** The plan's bound is `≤ 36` (column 4), `total < 2^56`.
- **R1-3 (fixed).** `JumpConstraintsB`'s docstring and D2: `V_COND = 5`, `W = 12`, `B = 13`.
- **R1-4.** Batch 2 item 1.
- **R1-5.** Left to the merge.
- **R1-6 (fixed).** `a1 ← x12` at `Stack` 16.

Round 2's head: `06ff1a21a` (fix(formal): rv64mc's LayoutOk states the tables and the blocks' owners). Evidence: `lake build Rv64mc.Proof.Layout.LayoutOkB Rv64mc.Proof.Layout.JumpConstraintsB` -> `Build completed successfully (4605 jobs)`.

## Batch 2

Head `8222862e7`. Commits on round 2's head:
- `017473673` feat(formal): rv64mc's stacked_blocks with no abort and its value
- `2055d7a38` feat(formal): rv64mc's bus_layout with no abort, at the image
- `8222862e7` feat(formal): rv64mc's constant tables' facts for LayoutOk

### B2-D1. `HoldsT.of_holds_lower` and 186 with its value (`Proof/Runtime/RaiseB`, `Proof/Layout/StackedBlocksBF`)

- **What.**
  - `Env.lowerHeap_self` (`e.lowerHeap e.heapEnd = e`) and `Env.lowerHeap_lowerHeap` (a lower end of a lower end is a lower end of `e`).
  - `Windows.raise` and `InWin.raise`, from a lower end back to `e₀`, where `e₀.heapEnd ≤ HEAP_END`.
  - `HoldsT.of_holds_lower`: from `HoldsT (e₀.lowerHeap h) … Pre Post Out Stop` and `Holds e₀ … Pre' Post' Out'`, if `Pre` and `Windows` at the lower end give `Pre'`, conclude `HoldsT (e₀.lowerHeap h) … Pre (Post ∧ Post') Out Stop`.
  - `StackedBlocksBF.combine` and `SpecBF`: precondition `PreB`, postcondition P5b's `StackedBlocksW.PostF` (the blocks are `Model.stackedBlocksRust n`, so each is below `n`). It is the combination of `StackedBlocksB` at the lower end with `stackedBlocksF.holds_abort` at `e₀`.
  - Table theorems `BoolB1e2.stackedBlocksBF e₀ h` and `stackedBlocksBFW`, over `hnext` and `hend` of `e₀`.
- **Why.**
  - P5b's functional proof takes `alloc`'s total contract, so it needs `hend`, and it cannot be instantiated at the lower heap ends that `within` needs.
  - The machine does not read the environment, so `TContract.and_contract` combines contracts at different environments: `HoldsT.of_holds`' proof, with the partial contract's precondition supplied by a hypothesis.
  - A `Table` theorem stated at every `e₀.lowerHeap h` serves both its caller at `e₀` (by `lowerHeap_self`) and `within`'s family (by `lowerHeap_lowerHeap`), with `hend` always about `e₀`.
  - This is a re-proof-free route, so stack's no-abort proof can take every block `< n` from the postcondition. It is the combinator R1-4 suggested.
- **Claims.** `PostF`'s `PostT` comes from the lower-end contract. Only P5b's two value conjuncts (length and `UsizesAt`) are taken from the `e₀` contract, so no fact that reads `heapEnd` crosses between the environments.
- **Evidence.** `lean-check` of `RaiseB` 2.30 s and `StackedBlocksBF` 2.29 s, with no message; `Table/BoolB1e2` 2.24 s.

### B2-D2. `bus_layout` (150, `Proof/Bus/BusLayoutB`)

- **What.**
  - Budget `blBudget = 72 n + 106` for `n = nb + nf`, and `PreB = PreT ∧ Fits`.
  - `NB c M := NEXT M ≤ NEXT m + c`, with charges `c27 = 8 n + 7` (the sizes), `c37 = 32 n + 85` (plus `reserve`'s `24 n + 71`), `c73 = 40 n + 92` (plus `stack_offsets`' `8 n + 7`) and `c95 = 56 n + 99` (plus the placements' `16 n + 7`). The split's `16 nb + 7` must fit by `72 n + 106`.
  - Parts `at54B`, `at74B`, `loop1B`, `at90B`, `at118B`, `at146B`, `loop2B` and `at190B` each take and give `NB` beside the total proof's invariant. `at214` and `fin` are reused unchanged, since nothing allocates from the label 107 on.
  - Helpers: `rb_gen` (`reserve`'s charge), `shr59`, `saved_next`; plus `total`, `preB_lower`, `within`.
- **Why.**
  - The aborts are as follows:
    - `alloc`'s null checks: refuted from `AllocPost`'s block at or above `NEXT`.
    - The capacity checks `n >>> 59 ≠ 0` before `stack_offsets`' result is used: refuted by `n < 2^30`, which the total proof already derives from the windows.
    - The split's `assert_failed`: `nf ≤ x18 = nb + nf`, refuted in both `loop2B` and the `n = 0` branch of `at146B`.
    - The callees' own aborts: their second contracts.
  - `WordsT` (the framework's sizes) only weakens at a lower end (`heapEnd ≤ q`), so `preB_lower` needs no `Placed`.
  - A single `NB` threaded through the cuts is simpler than restating each invariant.
- **Claims.** The arguments of `BoolB1e2.busLayoutB` are `memcpyN`, `stackOffsetsW`, `allocW`, `reserveUsizeW`, `splitOffAssertFailed` and `handleError`. None needs `hend`.
- **Evidence.** `lean-check.sh Rv64mc/Proof/Bus/BusLayoutB.lean` -> `time 16.91 s`, no message.

### B2-D3. Item 4: the constant tables (`LayoutOkB`)

- **What.**
  - `FormIdxOk w f`: every monomial index below `w`, with its `Decidable` instance.
  - `tablesRust_opcode`: every opcode is `< 6`.
  - `tablesRust_idxOk`: every flush's form indexes only its table's columns.
  - `tablesRust_countColumns`: every count column is `< width`.
  - `tablesRust_coords`: every flush has `≤ 16` coordinates.
  - Each is proved by `decide +kernel` on the closed term `tablesRust`. Each check takes about 2 s; the coefficients are never forced, since the decision reads only the monomials.
- **Why.** These are what `LayoutOk.tables` carries to 49's and 177's `OpPre` and to 146's `IdxOk`. Moving from the Model `Form` to the memory `ts` of `ESumFormB.IdxOk` goes through P5's `FormIn` (`TermIn`'s `UsizesAt` of the monomial), which is owed at 146's call sites.
- **Not done.**
  - `stackOffsetsRust_log`, the induction that gives `vars` and `stackLog`.
  - The fields `blocks` (from `busBlocksRust` with `tablesRust_opcode` and `tablesRust_coords`) and `tables` (by construction) of `buildLayoutRust_ok`.

### Batch 2 evidence (final)

```
campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.TableB Rv64mc.Proof.Layout.KeccakShapeB Rv64mc.Proof.Layout.JumpConstraintsB Rv64mc.Proof.Layout.ConstraintsB Rv64mc.Proof.Layout.TermB Rv64mc.Proof.Layout.ConstantB Rv64mc.Proof.Layout.ColB Rv64mc.Proof.Layout.ProdB Rv64mc.Proof.Field.ESumFormB Rv64mc.Proof.Layout.FormEvaluateB Rv64mc.Proof.Multilinear.StackOffsetsB Rv64mc.Proof.Layout.StackedBlocksB Rv64mc.Proof.Layout.StackedBlocksBF Rv64mc.Proof.Runtime.RaiseB Rv64mc.Proof.Bus.BusLayoutB Rv64mc.Proof.Layout.LayoutOkB Rv64mc.Table.BoolB1e Rv64mc.Table.BoolB1e2
-> Build completed successfully (5670 jobs).
```

- No warning from these modules.
- No `sorry`, `admit`, `native_decide`, `bv_decide`, `implemented_by`, `axiom` or `maxHeartbeats` in the new files.
- No line over 120 characters, and no em-dash or en-dash.
- Pins:
  - `Table/BoolB1e2` now has 8 theorems, all pinned.
  - `HoldsT.of_holds_lower`, `StackedBlocksBF.combine`, `BusLayoutB.total` and `LayoutOkB.tablesRust_idxOk` are pinned to `[propext, Classical.choice, Quot.sound]`.
- `git status` is clean.

### Batch 2 not done

- **182 `stack`.** Not started; this is the next one.
  - Its two bounds checks (`kappas[block]` in loop 1, `offsets[block]` in loop 2) need every block word `< n` in memory, kept from `stacked_blocks`' return through `reserve`, `stack_offsets` and `try_allocate_in`.
  - `StackedBlocksBF` now gives the value. The work left is a content invariant `∀ j < nb, B[j] < n` added to `Inv86`, `L1`, `Inv136`, `Inv142` and `L2`, kept by the callees' frames (the blocks' buffer lies below `NEXT` at each call and in no `Out`) and by the loops' stores into later blocks. To that is added the same `NB` threading as `BusLayoutB`, with charges `sbBudget n`, `reserve(nb)`, `8 nb + 7` and `16 n + 7`.
  - The Table theorem takes the form `StackedBlocksBF`'s takes, at every `e₀.lowerHeap h`.
- **181 `column_kappas`.** Not started. It is as batch 1 said: the same `NB` route plus the capacity invariant `cap ≤ 2 len + 8`, and the tables' opcodes kept in memory and below `6` and below `heights.len`. With `LayoutOk.tables` and `tablesRust_opcode`, the opcode bound is now a Model fact at the call site.
- **`LayoutOk`'s proof**: started only with the constant tables (B2-D3).

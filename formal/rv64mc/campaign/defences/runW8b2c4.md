# Defence: wave 8, track B2c (MainSpecB: the bus), batch 4

- Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b2c4`.
- Base `edea1a4b0`. Head `ca53cc72d`. Diff `edea1a4b0..ca53cc72d`.
- Commits:
  - `d5ea40a5f` feat(formal): rv64mc's table_sumcheck no-abort contract, its budget, and the layout's block indices
  - `ca53cc72d` feat(formal): rv64mc's table_sumcheck with no abort (54)

Parts were written by four sub-agents against the join invariants I fixed in `Defs` (A: `Ent`, `Point`, `W`; C: `R`, `RA`, `RB`, `RL`; D1: `TF`, `TA`, `TE`; D2: `TB`, `TC`, `TD`). I wrote `Defs`, `Lower`, `TableSumcheckB.lean` (`tail_okB`, `keptB`, `totalB`, `within`), `LayoutOkI`, `ConstraintsBL`, `Table/BoolB2c4` and the docs, and fixed the parts' joins after two interface findings (D3).

Paths are relative to `formal/rv64mc/`.

## Summary

| # | function | what | where |
| --- | --- | --- | --- |
| 54 | `table_sumcheck` | no-abort contract designed and stated (`PreB`: `Shape` P0 to P5, ground, stream, `Fits`), budget `ts` below `2^30` at the image's shape | `Proof/Bus/TableSumcheckB/Defs` (`Shape`, `ts`, `ts_lt`, `PreB`, `PostB`, `specB`, join invariants), `Lower` (`preB_lower`) |
| (54) | layout | `LayoutOkI`: `LayoutOk` with the blocks' coordinates `FormIdxOk` against their owner's width, of every `buildLayoutRust` layout | `Proof/Layout/LayoutOkI` (`LayoutOkB.LayoutOkI`, `buildLayoutRust_okI`, `LayoutOkI.tables_width`) |
| 145 | `Table::constraints` | second no-abort contract with the result's length `N_CONSTRAINTS[opcode]` (`LenNc`) | `Proof/Layout/ConstraintsBL` (`totalL`, `withinL`); `Table/BoolB2c4.constraintsBL`, `constraintsWL` |
| 54 | `table_sumcheck` | no abort under `PreB`, `PostB` | `Proof/Bus/TableSumcheckB` (`tail_okB`, `keptB`, `totalB`, `within`), parts `TableSumcheckB/*`; `Table/BoolB2c4.tableSumcheckB`, `tableSumcheckW` |

## Decisions

### D1. 54's precondition (item 1)

- **What.** `PreB := TableSumcheckT.PreT ∧ Shape ∧ Ground m tr false ∧ StreamPlaced env m tr ∧ Fits env tsBudget`, with `tr = m[top + 24]` the transcript. `Shape env regs m` (memory of the entry):
  - `tabLow`, `hLow`: the tables (80 bytes each, `a1`/`a2`) and the heights (`a3`/`a4`) below the entry's `NEXT` (or none). Why: the proof reads their words (opcodes, heights) at later memories; below `NEXT` nothing `table_sumcheck` or its callees write reaches them (`TableSumcheckT.keep_low`). `Ctx` alone gives only `InWin`.
  - P0 `hT`: `heights.len() ≤ tables.len()` (`weights[index]`, `weights` of `tables.len()`).
  - P1 `hEq`: every height at most the equality point's length (`equality_point[variable]` with `variable < max height`).
  - P2 `op`: every zipped table's opcode below `6` (`table.width()`, `TABLE_WIDTHS[opcode]`, and `n_constraints`).
  - P3 `nc`: `ncSum (zN) ≤ constraint_powers.len()`, `ncSum t` the first `t` tables' `N_CONSTRAINTS[opcode]` and `zN = min(min(tables, heights), bus_forms)` the terminal zip's length (`constraint_powers[cursor..cursor + n]`).
  - P4/P5 `forms`: for `k < zN`, `bus_forms[k]` is `FormsAt env m _ fs` with `fs.length = form_powers.len()` (P5, `dot(form_powers, form_values)`) and every `f ∈ fs` `FormIdxOk (TABLE_WIDTHS[opcode k])` (P4, `Form::evaluate` against the row's values of that length).
  - `eqP`: the equality point `Placed` (or empty), only for `HoldsT.within` (lowering `Ctx.eq`'s window).
- **Why `FormIdxOk` against `TABLE_WIDTHS[opcode]`.** The row's values come from `next_scalars(table.width())` (`NextScalarsEB.LenEq`), and `LayoutOkI.tables_width` turns the caller's `(l.tables.getD owner default).width` into `TABLE_WIDTHS[owner]`.
- **Callee gap found: `Table::constraints`' length.** `ConstraintsT.PostT` says "empty or two elements"; `dot` of the constraint powers' range (`n_constraints()` elements) with the constraints asserts equal lengths. New second contract `ConstraintsBL.SpecBL`: `PostT ∧ LenNc` (`vecLen = N_CONSTRAINTS[opcode]`), proof `ConstraintsB.total`'s with two closing goals (`nc_ne4` for the empty arm, `jump_constraints`' length `2` for opcode `4`).
- **R1-N3 (batch 2) done as planned.** `LayoutOkB.LayoutOkI := LayoutOk ∧ idx` (structure with fields `ok`, `idx`), proved once at `buildLayoutRust_ok`'s site (`buildLayoutRust_okI` from `buildLayoutRust_ok` and `FormIdxGlue.buildLayoutRust_idxOk`). It is in `LayoutOkB`'s namespace (a new file, `Proof/Layout/LayoutOkI.lean`; the name `LayoutOkI.LayoutOkI` trips the duplicate-namespace linter).

### D2. The budget (satisfiability)

- `ts e t f = cR e t + t * pT f`, `cR e t = c6 e t + t * pR e`, with `e` the equality point's length (bounds the maximum height, so the rounds and every `point[..h]`), `t` the tables, `f` the form powers: `vec![None; n]` `96 e + 224`; `sumcheck` `16 e + 7 + e * srpS 4` (`srpS 4 = 2602`); the point's `alloc(16 n)` and `reserve(n)` (`48 n + 135`, charged although it does not grow); `vec![ONE; t]` `64 t + 160`; the rows' `alloc(48 t)`; per row `alloc(16 h)` and `next_scalars(width)` (`width ≤ 92`: `nsBudget 92 = 420235 = nsW`); per pass `constraints` `39`, the forms' values' `alloc(16 f)` and `reserve(f)` (`48 f + 135`).
- `ts_lt : e < 64 → t ≤ 6 → f ≤ 3 → ts e t f < 2^30` (at most `2778 * 63 + 112 * 6 + 540 + 6 * 421250 + 6 * 373 < 2^30`). The image's bounds: the equality point is `verify_gkr_grand_products`' point, of `depth < 64` elements (152's `PostX`, 48 checks `depth < 64`); six tables; three form powers (`N_TREES`). Part of walk's (42) `Fits` (54's caller).

### D3. Findings at the joins (stage 2)

- **`S349B` lacked the opcode** (agent D2): `Table::constraints` is called with `a1 = x25`, the opcode `ta_ok` loads before `n_constraints`; without it neither `ConstraintsB.PreB`'s `opcode = 4 → 14 ≤ cols` nor `LenNc` against `x21` closes. `S349B` now carries `(R .x25).toNat = opN regs m t`, supplied by `TA.ta_okB` (the word read equals the entry's by `keep_low`).
- **The empty constraints' pointer** (agent D2): `dot`'s `PreS` asks the slice `Owned` even when empty; `ConstraintsT.PostT` does not say an empty result's pointer is the dangling `8`. D2 first combined `CsW` with the total `ConstraintsOwnT.SpecT`, whose `Table` instance (`BusT7c2.constraintsOwn`) needs `hend` (the heap's end), which `HoldsT.within` cannot lower. Instead `ConstraintsBL.SpecBL`'s post is now `ConstraintsOwnT.PostT ∧ LenNc` (the executor closes the extra goal), and `CsW` reads it.
- **`S427B` carries `c = nF`** (`dot(form_powers, form_values)` in `te_okB`) and `Shape` the equality point `Placed` (`eqP`, only for `Lower.ctx_lower`).
- **Name clashes** between the parts (`RsPreB`/`RsPostB` in `Point` and `TC`, `rowsX_keep` in `TF` and `TB`): renamed in `TC` (`RsPreC`, `RsPostC`) and `TB`/`TC`/`TD` (`rowsX_keepR`).

### D4. Aborts refuted (by the parts)

- `alloc`'s nulls: `AllocPost` (at least `NEXT ≥ 0x10000000`). Size checks (`16 n`, `48 tables`, `16 h`, `16 forms`) from `eqN < 2^58` (via `hCB.fit`) and windows.
- `equality_point[variable]`: `variable < N ≤ eqN` (`NX`, carried from the running maximum `MaxX` through `sumcheck`'s rounds). `weights[index]`: `index < nH ≤ nT`.
- `point[..h]` (`slice_index_fail`): `h ≤ N` by `NX`, the height read equal to the entry's (`Shape.hLow`, `keep_low`).
- `TABLE_WIDTHS[opcode]` (`panic_bounds_check`): `Shape.op`, the opcode read equal to the entry's (`Shape.tabLow`).
- `constraint_powers[cursor..cursor + n]`: cursor `= ncSum t` (`L6B`), `ncSum (t + 1) ≤ ncSum zN ≤ cp.len` (`ncSum_mono`, `Shape.nc`).
- `dot`'s length asserts: `LenNc` against `x21`; `c = nF` (`Shape.forms`' `fs.length`).
- `Form::evaluate`: `FormIdxGlue.preG_of_formsAt` with `Shape.forms` moved from the entry's memory (`formIn_keep`), the row's values of `TABLE_WIDTHS[opcode]` elements (`RowsX`).
- callees' grounds and streams: `TX` (tag `0`, kept by every non-transcript call: `tag_keep`, `tag_call`), `sp_at`.

## New `Pre` conjuncts: which call-site fact discharges each

(walk 42 calls 54; walk is not no-abort yet, so all are owed.)

- `Ground`, `StreamPlaced`: walk's preceding `grind_check`/`sample` (`powers(xi, ..)` keeps the transcript), as in 48.
- `tabLow`, `hT`, `op`: `layout.tables` (`LayoutOk.tables`: `tablesRust`, six tables, opcodes below `6`), heap-allocated by `build_layout`; `layout.table_log_heights` six entries below `NEXT`.
- `hEq`: heights `≤ 30` (`LayoutBounds`) against `bus.point`'s length (`depth`, at least every height: the push stacking contains every table's block).
- `nc`: `constraint_powers` is `xi_powers.split_at(n_constraints)` with `n_constraints = Σ tables' n_constraints`, so equal to `ncSum 6`.
- `forms`: `bus.forms[owner][side]`, built by `add_scaled` from the blocks' coordinates; `FormIdxGlue.rowsIdxOk_foldl_sideStep` with `LayoutOkI.idx`/`tables_width`; `N_TREES = 3` forms per table, `form_powers` of `N_TREES`.
- `eqP`, `hLow`: heap-allocated vectors.
- 145 `SpecBL`: `PreB` unchanged (`ConstraintsB.PreB`), discharged in 54's pass (`TB`).

## New `Post` conjuncts: which caller uses each

- 54 `PostX` (ground `0` unless `Err`): walk's next transcript call.
- 145 `LenNc`: 54's `dot(constraint_powers[cursor..cursor + n], constraints)` (`DtW`'s equal lengths).

## Evidence

```
export LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots
campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.LayoutOkI Rv64mc.Proof.Layout.ConstraintsBL \
  Rv64mc.Proof.Bus.TableSumcheckB Rv64mc.Table.BoolB2c4
-> rc=0, Build completed successfully (6150 jobs)   (runW8b2c4/final.log; the tree committed as ca53cc72d)
stage 1: same with TableSumcheckB.Defs -> rc=0 (5760 jobs), runW8b2c4/stage1.log
```

- Only warning in the logs: the existing `Proof/Field/Reverse.lean` module-system note.
- `grep -n "sorry|admit|native_decide|bv_decide|implemented_by|^axiom|trace_state|—|–"` over the 21 new Lean files: empty. No line over 120 characters (Python `len`).
- Heartbeat raises (each with a reason comment; measured by the part's agent with `#count_heartbeats in` in a scratch copy through `lean-check.sh <copy> 1800 6`, about 1.5x): `TA.ta_okB` 239711 -> 360000 (`d1/tacount-final2.log`); `RB.rb2_okB` 284316 -> 430000 (`c/RBcount.lean`); `W.l3B` 621536 -> 950000 (`a/wcount3.log`, run with a 7 GB cap after a 6 GB one was killed; peak 6.1 GB). No other raise.
- `#guard_msgs in #print axioms` pins `[propext, Classical.choice, Quot.sound]` on `totalB`, every part's interface theorem (`ent_okB`, `err_okB`, `pt_okB`, `w_okB`, `rows_okB`, `err473_okB`, `z481_okB`, `z312_okB`, `l6B`, `te_okB`, `ta_okB`, `fin_okB`, `ok928_okB`, `z630_okB`, `tb_okB`, `tc_okB`, `mid_okB`), `ConstraintsBL.totalL`, `buildLayoutRust_okI`, `LayoutOkI.tables_width`, and the `Table` theorems `constraintsBL`, `constraintsWL`, `tableSumcheckB`, `tableSumcheckW`.
- `Table` hypotheses: `hnext`, keccak tables, clmul table, the data references of `from_elem::<Option<E>>`'s `None`, `n_constraints`' table and `table_sumcheck`'s widths table, as `BusT7c2.tableSumcheck` (minus its `hend`).

## Not done

- 54's preconditions are owed by walk (42), not yet no-abort; the call-site argument above is a plan, not Lean. In particular `hEq` (every height at most `bus.point`'s length) rests on the push stacking's depth bounding every table's height, and `eqP`/`hLow`/`tabLow` on the layout's vectors being heap-allocated.
- No `sites2.py` run for 54's caller (walk's call is not proved; the conjuncts above are argued from `lib.rs:315-330`).

## Where to look hardest

1. `Defs.Shape` against the Rust (`bus.rs:256-297`): that P0 to P5 are exactly what the aborts need and true of walk's arguments (above all `hEq`, and `nc` as `ncSum zN ≤ cp.len`).
2. `Defs.ts` against the parts' charges: each part's budget step (`fit_*` lemmas in `Ent`, `Point`, `W`; `fit_row`, `row_step`, `ns_le` in `RA`/`RB`; `room` in `TB`/`TC`) within `c1`..`c6`, `pR`, `pT`.
3. D3's joins: `S349B`'s `x25`, `ConstraintsBL`'s strengthened post (the stage-1 commit states `PostT ∧ LenNc`; the stage-2 commit changes it to `ConstraintsOwnT.PostT ∧ LenNc`).
4. `Lower.ctx_lower`: every window of `Ctx` lowered from a `Placed` fact.
5. `Ent`'s running maximum `MaxX` through `sumcheck` (`S65B`'s `NX` on `x21`).

## Coordinator note (review R1)

Clean. P1 holds at every input reaching 54 (the push layout's depth bounds every height), not from `LayoutBounds` as the defence says; `LayoutOkI` needs a `heights` field to carry it. `LayoutOkI` is a Model-level lemma, not yet produced by a contract. What `walk` owes is in the note after the no-abort table.

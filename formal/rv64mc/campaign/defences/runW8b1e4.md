# Defence: wave 8, track B1e (MainSpecB: layout), batch 4

- Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b1e4`.
- Base `1e562c579`. Head `f2035124d`.
- Commits:
  - `040863d6b` feat(formal): rv64mc's LayoutOk of every layout build_layout's Model returns, and BusLayoutOk
  - `f2035124d` docs(formal): rv64mc's column_kappas sp <= a0 docstring and hlo in the no-abort legend

Paths are relative to `formal/rv64mc/`.

## Summary

| item | what | where |
| --- | --- | --- |
| 1 | `LayoutOk (l)` for every `buildLayoutRust len lm rows = some l` with `rows.length = 6` | `Proof/Layout/LayoutOkModel.buildLayoutRust_ok` |
| 1 | `stackOffsetsRust_log` (every size at most the log size, total below `2^64`), `stackOffsetsRust_lt` (log size below `64`, total at most `2^63`) | `LayoutOkModel` |
| 1 | `BusLayoutOk` (push, pull, count stackings: depth at least every framework size and block `log_rows`, below `64`) from `LayoutBounds`, and of `buildLayoutRust`'s value | `LayoutOkModel.BusSideOk`, `busSideOk`, `BusLayoutOk`, `LayoutBounds.busLayoutOk`, `buildLayoutRust_busOk` |
| nits | R3-2: `ColumnKappasB.PreB`'s docstring says `sp ≤ a0` serves `op_keep`; R3-1: `hlo` in the no-abort legend | `Proof/Layout/ColumnKappasB`, `notes/total-status.md` |
| 2 | `build_layout` 45's no-abort contract: callees surveyed, missing contracts listed below | not started (see Not done) |

## Decisions

### D1. `stackOffsetsRust_log` through the existing refinement, not a new induction over `stackPass`

- **What.** `stackOffsets_snd : (stackOffsets sizes).2 = log2Ceil (sizes.map (2 ^ ·)).sum` (the placing fold's second component is the sum, `foldl_place_snd`; the order is a `mergeSort` of `range`, a permutation, so the sum is the sizes'). `stackOffsetsRust_log` is `Model.stackOffsetsRust_eq`'s second conjunct (Rust's log size is the specification's while the total is below `2^64`) composed with `stackOffsets_snd` and `le_log2Ceil` (`2^k ≤ N → k ≤ log2Ceil N`); `stackOffsetsRust_lt` the same with `log2Ceil_le`.
- **Why.** The brief and batch 3 planned an induction over `stackPass`/`stackStep` with a no-wrap bound. The Model already has that induction (`stackOffsetsRust_eq`: `stackPasses_eq` and `stackFold_rel` carry the word fold to the natural fold while the total fits), so the only new content is that the natural total is the sum. The no-wrap condition stays a hypothesis (`sum < 2^64`, `≤ 2^63`), discharged at the uses from `sum_pow_le` (`length * 2^M`).
- **Claims.** No fact is lost: the hypothesis is exactly `stackOffsetsRust_eq`'s; at `build_layout` the total is at most `158 * 2^36`, at the bus at most `1027 * 2^30`.
- **Evidence.** `campaign/scripts/lean-check.sh Rv64mc/Proof/Layout/LayoutOkModel.lean` -> `time 2.48 s, peak 2918240 KB`, no message.

### D2. The kappas through their sources (`Src`, `srcOf`)

- **What.** `Src := mem | bc | k4 | ht opcode`, `Src.eval lm lb hs`, `srcOf ts` (the same fold as `columnKappasRust` over sources); `columnKappasRust_src : columnKappasRust ts lm lb hs = (srcOf ts).map (Src.eval lm lb hs)` for every `ts` (induction over the fold). Facts of the constant `srcOf tablesRust` by `decide +kernel`: `srcOf_length` (`158`), `srcOf_four` (column `4` is `.k4`), `srcOf_slot` (every column `c < 158` with `qkeccakSlotRust c` some is `.ht 5`), `four_mem_stackedBlocks` (`4 ∈ stackedBlocksRust 158`).
- **Why.** `vars` for a Keccak slot column needs its kappa to be the Keccak table's height (`heights[5]`), which is at most column `4`'s kappa `heights[5] + slotBits`, a stacked block. Which table a column belongs to is a fact of the constant tables, but the kappas depend on the variable sizes; the sources separate the two so that the constant part is a kernel evaluation and the variable part a `map`.
- **Claims.** `src_eval_le`: every source's kappa at most `36` from `lm, lb ≤ 30` and every height `≤ 30` (`slotBits = 6` through `slotBits_twelve`, `qkeccakSlotBits_eq`). `decide +kernel` evaluates only widths, opcodes and `qkeccakSlotRust` of `158` columns; the whole file checks in under 3 s.
- **Evidence.** As D1.

### D3. `buildLayoutRust_ok`

- **What.** `layoutOk_of` (private) proves `LayoutOk` of the structure `buildLayoutRust` builds with its sizes abstract (`lmN`, `lb`, `heights`, `ps`) from `lmN, lb ≤ 30`, every height `≤ 30`, `9 ≤ heights[5]`, the `mapM` equation and `LayoutBounds`; `buildLayoutRust_ok` unfolds `buildLayoutRust` as `Model.buildLayoutRust_bounds` does and applies it (`heights_five` for `9 ≤ heights[5]`, by cases on six rows).
  - `bounds`: `buildLayoutRust_bounds`.
  - `columns`, `kappa`: `mapM_some` (length and pointwise) over `zipIdx`, `placementRust_some` (both branches put `kc.1`).
  - `vars`: a placed column is either a Keccak slot column (D2: kappa `heights[5] ≤ kappas[4] ∈ sizes`) or has an offset, so lies in `stackedBlocksRust` (`foldl_set_some`: the offsets start `none` and are set only at the blocks); in both cases its kappa is one of the stacked sizes, at most `(stackOffsetsRust sizes).2 ≤ stackLog`.
  - `stackLog`: `max 16 _`, and `stackOffsetsRust_lt` with `sum ≤ 158 * 2^36 ≤ 2^63`.
  - `keccak`: `rfl`, `heights_five`, `getD_le`. `tables`: `rfl`.
  - `blocks`: `mem_busBlocksRust` (every block owned by a table of `ts`, its coordinates a flush of that table's or one column) with `tablesRust_opcode`, `tablesRust_coords`.
- **Why.** Abstracting the sizes keeps the kernel from evaluating `stackedBlocksRust 158` during unification: a first version with `set kappas` and an `rfl` for the offsets' fold hit 200000 heartbeats at `whnf`; `generalize` over `columnKappasRust …` and the `rfl` stated as `stackRust_fst` over a variable `kappas` removed it. No heartbeat option is raised.
- **Claims.** `LayoutOk` is unchanged (batch 1's statement); no field was found false. Batch 1's open point (`vars` for the Keccak slot columns) is closed as its plan read it.
- **Evidence.** As D1. Pins `#guard_msgs in #print axioms` on `stackOffsetsRust_log`, `stackOffsetsRust_lt`, `LayoutBounds.busLayoutOk`, `buildLayoutRust_ok`, `buildLayoutRust_busOk`: each `[propext, Classical.choice, Quot.sound]`.

### D4. `BusLayoutOk` stated per side, from `LayoutBounds`

- **What.** `BusSideOk fw bs`: every `s ∈ fw` and every block's `logRows` at most `(busLayoutRust fw bs).depth`, and the depth `< 64`. `busSideOk` from sizes `≤ 30` and `fw.length + bs.length ≤ 2^32`. `BusLayoutOk l`: the three sides `verify_bus_balance` builds (`[0, lm, lb]` with push and pull, `[]` with count). `LayoutBounds.busLayoutOk` from `LayoutBounds` (sizes `≤ 30`, counts `≤ 1024`).
- **Why.** Scope row T5 asks: push depth at least `log_memory`, `log_bytecode` and every block's `log_rows`, and `< 64`. Stating it from `LayoutBounds` (not from `buildLayoutRust`) lets the bus track use it with any layout it has bounds for; `buildLayoutRust_busOk` gives it for `build_layout`'s value.
- **Claims.** Not stated: "push depth at least every table's height", which needs every table to push (true of `tablesRust`, `Flushes::pair`); a caller gets it from `blocks` with a push block per table.
- **Evidence.** As D1.

## New `Pre` / `Post` conjuncts

- No new contract on the binary in this batch: `LayoutOkModel` is Model only. Its consumers are 45's second contract (owed: `LayoutIn` of `buildLayoutRust`'s value, then `buildLayoutRust_ok`) and the bus, table, Keccak and WHIR tracks (`LayoutOk`, `BusLayoutOk` as hypotheses on the Model value).
- `ColumnKappasB.PreB`: docstring only.

## Evidence (final)

```
campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.LayoutOkB Rv64mc.Proof.Layout.LayoutOkModel Rv64mc.Proof.Layout.ColumnKappasB Rv64mc.Table.BoolB1e3
-> Build completed successfully (5680 jobs).
```

- No warning from these modules (the only warning is the pre-existing `Proof/Field/Reverse.lean` module-system note).
- `grep -n "sorry\|admit\|native_decide\|bv_decide\|implemented_by\|^axiom\|maxHeartbeats" Rv64mc/Proof/Layout/LayoutOkModel.lean`: empty. No line over 120 characters (Python `len`), no em-dash or en-dash.
- `git status` clean.

## Not done

- **Item 2, `build_layout` 45's no-abort contract: not started.** Its callees (from `Table/LayoutT7a7.buildLayout` and `BuildLayoutT.total`/`outer_ok`) and their no-abort contracts:
  - present: `alloc` (B0), `reserve` usize 173 and `BusBlock` 178, `do_reserve_and_handle` 39, `keccak_shape` 180, `column_kappas` 181, `stack` 182, the placement iterator's `next` 183, `count_columns` 177 (`countColumnsWinB`), `col` 179; `memcpy` 223/227 and the drops 72, 71, 73 have total contracts with no stop already (`MemcpySpecT`, `DropSliceSpecT`, `DropTablesT.SpecT`, `DropT`), so need only heap use (none: they allocate nothing); `handle_error` 8 and `panic_nounwind_fmt` 17 are abort sites to refute.
  - missing: **175 `tables`** (total contract with `AbortStop`), whose callees `flushes_keccak` 187, `flushes_arith` 188, `flushes_set` 189, `flushes_deref` 190, `flushes_jump` 191 have no no-abort contract yet (track P5 proves them functionally), plus `slice_index_fail` (refuted) and `keccak_f` 114 (`KeccakFSafeT`); **176 `extend_trusted`** of `Vec<BusBlock>` with closure 2 (`ExtendTrustedKeepT.SpecT` has `AbortStop`); **168 `Vec<Form>::clone`** (`CloneFormsFreshT.SpecT` has `AbortStop`; track B1a's list item 3).
  - `bus_layout` 150 is not a callee of `build_layout` (it is `verify_bus_balance`'s); its no-abort contract exists (`BoolB1e2.busLayoutB`), and `BusLayoutOk` is what its callers' bounds checks will read.
  - Obstacle: with 175, 176 and 168 missing, 45's proof (`BuildLayoutT`, 25 modules, 5335 lines) cannot be re-run with no stop; the budget for its `Fits` is a constant (review R1: under 1 MB).
- **`LayoutOk` in memory**: the transport through 45's second contract (`LayoutIn`, P5's functional posts) is still the plan in batch 1's defence, step 4.

## Where to look hardest

1. `srcOf_slot` and `four_mem_stackedBlocks` (D2): that the slot columns' kappa is `heights[5]` is what `vars` rests on for them; the statement quantifies `c < 158`, and `hlen` ties `158` to `kappas.length`.
2. `foldl_set_some` against `stackRust`'s fold: `stackRust_fst` restates the pattern-matching lambda as `p.1`, `p.2` by `rfl`.
3. `BusSideOk`'s shape (D4): whether the bus track needs the depth bound against tables' heights rather than blocks' `logRows`.
4. `heights_five`'s lambda: it must be `buildLayoutRust`'s (`exact layoutOk_of … (heights_five rows hrows) …` checks it).

## Coordinator note (merge)

Review R4-1: below `tables` (175), the five flushes call about 13 functions with no no-abort contract yet (the `Flushes::*` helpers 194 to 197, 205, 210; `layout_limb` 209; `Form::add` 193; the `Form::sum`s 203, 204, 207; `keccak_cell_lanes` 208; and their callees 198, 200, 211, 163), so `build_layout`'s (45) contract waits on all of them.

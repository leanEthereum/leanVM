# Defence: wave 8, track B2c (MainSpecB: the bus), batch 1

- Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b2c`.
- Base `4af5b6fdc` (the brief names `5ee9b72a8`; `4af5b6fdc` is that commit plus the brief's own base commit, docs only). Head `6a7b752b6`.
- Commits:
  - `6a7b752b6` feat(formal): rv64mc's bus leaves with no abort (155, 130, 158)

Paths are relative to `formal/rv64mc/`.

## Summary

| # | function | what | where |
| --- | --- | --- | --- |
| 155 | `verify_bus_balance::{closure#0}` | `ColumnClaimT`'s contract with no stop, under `Fits` of `claimBudget = 16 len + 7` | `Proof/Bus/ColumnClaimB` (`claimBudget`, `ClaimPreB`, `ClaimSpecB`, `total`, `preB_lower`, `within`); `Table/BoolB2c.columnClaimB`, `columnClaimW` |
| 130 | `ColumnClaim::on_stack` | `OnStackT`'s contract with no stop, under `ColOk` and `Fits` of `osBudget` | `Proof/Bus/OnStackB` (`colW`, `varW`, `osBudget`, `ColOk`, `PreB`, `specB`, `tailB`, `totalB`, `preB_lower`, `within`); `Table/BoolB2c.onStackB`, `onStackW` |
| 158 | `verify_bus_balance::{closure#2}` (framework) | `FrameworkT`'s contract with no stop, under `LenOk` and `Fits` of `fwBudget = 55` | `Proof/Bus/FrameworkB` (`fwBudget`, `LenOk`, `PreB`, `specB`, `total_rawB`, `totalB`, `inWin_frame`, `buf_lower`, `preB_lower`, `within`); `Table/BoolB2c.frameworkB`, `frameworkW` |
| 54 | `table_sumcheck` | not done; plan below | |
| 152, 48 | `verify_gkr_grand_products`, `verify_bus_balance` | plan below | |

`git diff 4af5b6fdc --stat`: four new Lean files, `README.md` (the `Proof/` bullet and the `Table/` list), `notes/total-status.md` (three rows appended at the end of "No-abort contracts"). No existing statement, spec or proof changed.

## Missing callee contracts, listed before starting (brief: "List what is missing")

- 155: `alloc` (`AllocB`), `memcpy` (no stop already), `handle_error` (refuted). Nothing missing.
- 130: `stack_point` (`StackPointB.specB`, `BoolB1b3.stackPointB`), `panic_bounds_check` (refuted). Nothing missing.
- 158: `alloc` (`AllocB`), `gpow` (`GpowT.specT`, no stop), `dot` (`DotB.safeB`, `BoolB1b.dotSafeB`), three panics (refuted). Nothing missing.
- 54: every callee has a no-abort contract (`FromElemOptB` 84, `SumcheckB` 85, `FromElemB` 58, `ReserveB` 38, `GrowOneB` 147, `NextScalarsB`/`EB` 44, `TableB.nConstraintsB` 49, `ConstraintsB` 145, `DotB` 28, `FormEvaluateB` 146, `AllocB`, `memcpy`, `E::mul`). Missing: a ghost-free form of `FormEvaluateB` (its contract is P5's functional one, over ghosts `ts cs`; `rv_autoT` skips a contract with uninstantiated ghosts), see the plan.
- 152: every callee has one (`SumcheckB`, `ShuntScalarsB` 171, `ShuntEvalB` 172, `FromIterOptB` 141, `DoReserveB` 39, `ReserveB` 38, `ConcatVecEB` 110, `SamplesB` 132, `GrindCheckB` 51, `SampleB` 52, `NextScalarB` 109, `polyEvalW` 108, `GrindingBitsT` 50 has no stop, `AllocB`).
- 48: missing `verify_gkr_grand_products` 152, `from_elem::<Vec<Form>>` 160 (`FromElemVecFormT`, safety only), and the heap-use corollary of `E::sum` over the chain 34 (`SumChainT`/`SideESum.SumChainAnyT`, no stop: only `within` is needed); `bus_grinding_bits` and `gpow` have no stop already.

## Decisions

### D1. `verify_bus_balance::{closure#0}` (155): `Fits` of the point's copy

- **What.** `ClaimPreB := ClaimPreT ∧ Fits env claimBudget`, `claimBudget regs _ = 16 (a3) + 7`. `total` is `ColumnClaimT.total`'s script with `alloc` through `AllocSpecB`, plus one closer for `alloc`'s `Fits` before it: the argument is `a3 <<< 4`, whose `toNat` is `16 a3` because `Fits` bounds `16 a3` by `heapEnd < 2^64` (no wrap); the nine stack saves before the call keep `NEXT` (the executor's simp normal form; the explicit `Env.next_setMem_stack` rewrites were reported unused, so they were dropped). The null branch to `handle_error` is closed by the executor from `AllocPost` (no goal left for it).
- **Why this budget.** The closure allocates exactly once, the copy, of `len · 16` bytes (template instruction 17, `x23 = x19 << 4`); `alloc` rounds `NEXT` by at most 7.
- **Claims.** Hypothesis indices shift by one against `ColumnClaimT` (`Fits` is `hpre_11`, `Windows` `hpre_13`); the rest of `ColumnClaimT`'s bullets apply unchanged. `preB_lower`: the slot is `Owned`, so `InWin` lowers (`OwnSliceB.inWin_lower`); `BufT` reads `NEXT` only.

### D2. `ColumnClaim::on_stack` (130): the column's bounds and `stack_point`'s budget read at the entry

- **What.** `PreB := PreT ∧ ColOk ∧ Fits env osBudget`.
  - `ColOk regs m := colW regs m < m[a2 + 112]`, the claim's column (`a1 + 24`) below the placements' count. Template instruction 42 compares exactly these words (`geu x13 x14` to the bounds-check panic).
  - `osBudget regs m := 400 ((m[a2 + 168] - varW regs m).toNat + m[a1 + 16].toNat) + 2300`, `StackPointB.stBudget` at the registers of `stack_point`'s call: `x15` the layout's `stack_log` (`a2 + 0xa8`), `x11` the placement's word `8` (`varW`, written `pl + (c <<< 4 + c <<< 3) + 8`, the executor's own address form), `x14` the claim's point length (`a1 + 16`).
- **Proof.** `tailB` is `OnStackT.tail` with `stack_point` through `StackPointB.specB` and an extra argument `hfit : Fits env stBudget R M` at the cut state, which closes the call's `Fits` goal by unfolding `Tactic.rf`. `totalB` is `OnStackT.total` with `ColOk` turned into `hcol` (a `BitVec` `<`) and passed to `rv_symT`: the bounds-check branch is pruned by the executor, and `hcol` replaces the branch hypothesis `hc` in the `elem_ok` bullets. At the call, `osBudget` at the entry is `stBudget` at the call: `NEXT` by `hn`, and the placement word read through the three saves by `getMem_setMem_ne` (the word is below `NEXT` or at or above `top`, the saves at `top - 8` to `top - 24`).
- **Why read at entry.** A budget must be a function of the entry state; the three words it reads are what the code loads (instructions 66 to 70), unchanged by the saves.
- **Note.** Where `variables > stack_log` the word difference wraps and no heap holds `osBudget`: `Fits` then fails at the caller, which is the intended consequence (P6's D3 finding: the caller owes `variables ≤ stack_log`, i.e. `OnStackW.Bound`, to discharge `Fits`).

### D3. The framework closure (158): one run, the lengths and a constant budget

- **What.** `PreB := PreT ∧ LenOk ∧ Fits env fwBudget`, `LenOk`: `weights` (header at the first capture, length at `+16`) of at least five elements, `memory` (third capture) of at least two. `fwBudget = 55` (the result's three `E`s, `48`, plus `alloc`'s rounding).
- **Aborts refuted.** `weights.len() ≤ 2` and `≤ 4` (template labels 131, 133, `slice_index_fail` with ends `3` and `5`), `memory.len() ∈ {0, 1}` (labels 138, 142, `panic_bounds_check`), `alloc`'s null (label 129, `panic_nounwind_fmt`, closed from `AllocPost`), `dot`'s assert (`DotB.safeB` over `DotSafeT.PreS`, the stack arrays the closure builds). With `LenOk` in the context, `rv_autoT` closes every goal itself: `total_rawB` has no script after it (the T proof's leftover window goals on `memory`'s buffer, which needed `2 ≤ len`, are closed by the executor from `LenOk`).
- **Heartbeats.** `total_rawB` is one straight-line run through five calls, as `FrameworkT.total_raw` (which carries `1600000`). Measured in a scratch copy with `#count_heartbeats in`: `Used 1785567 heartbeats`; set to `2700000` (1.5x), with a reason comment; the measurement is in the commit message.
- **`preB_lower`.** Every header and capture is in the caller's frame (`sp ≤ a`, so `Placed` by `.inr`), the two buffers `Live` (`.inl`): `inWin_frame`, `buf_lower`.

## New `Pre` conjuncts: which call-site fact discharges each

All three are owed by callers not yet proved no-abort (48 for 155 and 158, `extend_desugared` 64 for 130); none is discharged in Lean yet.

- **155** (`sites2.py closure0`: `VerifyBusBalance` 189 and 225; the third hit is closure 1 of `verify_stacked_opening`, another function): `ClaimPreT` as today (`BusBalT` discharges it). `Fits` of `16 len + 7`, `len` the point's length: `log_memory` (189) or `log_bytecode` (225), both at most 30 by `build_layout`'s checks; 48's running heap bound owes it.
- **130** (`sites2.py onStack`: one, `extend_desugared` step 19, `a0 = sp + 8`, `a1 = x21`, `a2 = x9`): `ColOk`: the claim's column is a committed column of the layout; `layout.placements` has one placement per committed column (`build_layout`'s stacking), so a fact of `LayoutOkB`'s kind owed by `extend_desugared`'s caller. `Fits` of `osBudget`: needs `variables ≤ stack_log` (`OnStackW.Bound`, owed by the layout) and the point's length (at most `stack_log`); then `osBudget ≤ 400 (2 · 30) + 2300`.
- **158** (`VerifyBusBalance` 394 and 408, the two `framework(..)` calls): `LenOk`: `weights = transcript.samples(1 << BUS_BITS)` (16 elements, `BUS_BITS = 4`, `crates/verifier/src/layout.rs:11`; `SamplesB`'s post gives the length) and `memory = transcript.next_scalars(2)?` (2 elements on `Ok`; `NextScalarsEB`'s `LenEq`). `Fits` of `55`: 48's running bound.

## New `Post` conjuncts: which caller uses each

No new functional post: each `Post` is the total contract's. The `…W` theorems add `NEXT' ≤ NEXT + budget`, for 48 (155 and 158: the claims' and the framework fingerprints' heap use in its running bound) and `extend_desugared` 64 (130).

## Evidence

```
$S/build.sh $S/build1.log Rv64mc.Table.BoolB2c      # lean-slot.sh --timeout 3600 lake build
-> rc=0, Build completed successfully (5740 jobs).   (before 6a7b752b6)
```

- Warnings in the log: 2, both the existing `Proof/Field/Reverse.lean` module-system note; none from the new modules.
- `campaign/scripts/lean-check.sh` (warnings as errors), no message: `ColumnClaimB` 8 s, `OnStackB` 7 s, `FrameworkB` 63 s (5.5 GB).
- `#guard_msgs in #print axioms` pins `[propext, Classical.choice, Quot.sound]` on `ColumnClaimB.total`, `OnStackB.totalB`, `FrameworkB.totalB` and all six `Table/BoolB2c` theorems; their only hypotheses are `hnext` and, for the framework, `hd` (the clmul table), both in the legend.
- `grep -n "sorry\|admit\|native_decide\|bv_decide\|implemented_by\|^axiom\|trace_state\|—\|–"` over the four new files: empty. No line over 120 characters (Python `len`). One `maxHeartbeats` (D3), with a reason comment.

## Item 2, not done: `table_sumcheck` (54)

Not started as a proof: the port is the size of `TableSumcheckT` (15 parts, 4166 lines), and its precondition needs vocabulary that does not exist yet (the forms' monomial indices against the tables' widths, read from memory). What a batch needs, in order:

### Aborts and what refutes each (from `crates/verifier/src/bus.rs:256-297` and the template)

| abort | template | refuted by |
| --- | --- | --- |
| `vec![None; n_rounds]` | call 101, `from_elem::<Option<E>>` | `FromElemOptB`, `Fits` of `96 n + 224` |
| `sumcheck(.., 4, ..)` | call 119 | `SumcheckB`: ground state `none` and the stream `Placed` at entry, count `4 ≥ 3`, budget of `n` rounds of count `4`; post: challenges of `n` elements, ground `none` |
| `point` (`rev().collect()`) | allocs 203/221, `handle_error` 145 | `n · 16 < 2^63` from `Fits`; `alloc` under `Fits` |
| `vec![ONE; T]` | call 295 | `FromElemB`, `64 T + 160` |
| `equality_point[variable]` | a `panic_bounds_check` (993 or 1009) | **P1**: `equality_point.len() ≥ max height` |
| `Vec::with_capacity(T)` (48-byte rows) | alloc 421, `handle_error` 441 | `48 T < 2^63`, `Fits` |
| `point[..height].to_vec()` | `slice_index_fail` 1003, alloc 509, `memcpy` 527 | `height ≤ max = point.len()` (sumcheck's post); `Fits` of `16 h + 7` |
| `table.width()` | `panic_bounds_check` 1015 (`x11 = 6`) | **P2**: every table's opcode below `6` |
| `next_scalars(width)` | call 549 | `NextScalarsEB`: ground `none`, stream `Placed`, budget `ns width`; post `LenEq` |
| `rows.push` | `grow_one` 569 | refuted as in the T proof (capacity `T`) |
| `n_constraints`, `constraints(evaluations)` | 687, 731 | `TableB.nConstraintsB` (P2); `ConstraintsB` (`evaluations.len() = width(opcode) ≥ 14` for opcode `4`, a data fact of the widths table `hdata`) |
| `constraint_powers[cursor..cursor + n]` | `slice_index_fail` 985 | **P3**: `constraint_powers.len() ≥ Σ_k n_constraints(table_k)` over the zipped prefix, carried as `cursor = Σ_{j<k}` in the terminal loop's invariant |
| `dot(cp slice, constraints)` | 743 | `DotB.sliceB`: equal lengths, i.e. `constraints()`'s result has `n_constraints` elements (needs `ConstraintsB`'s post to state it, or `N_CONSTRAINTS` against `constraints().len()`, pinned by a Rust test: a value fact still to state) |
| `forms.iter().map(evaluate).collect()` | alloc 775, `reserve` 801 | `Fits` of `16 |F_k| + 7` (`|F_k| = N_TREES = 3`) |
| `form.evaluate(evaluations)` | 841 | **P4**: every monomial index of every form of `bus_forms[k]` below `width(table_k)` (`ESumFormB.IdxOk`) |
| `dot(form_powers, form_values)` | 865 | **P5**: `form_powers.len() = bus_forms[k].len()` (both `N_TREES`) |
| `handle_error` 909, 1023, 1033 | capacity overflow / alloc null | the `Fits` bounds; `AllocPost` |

### `PreB` and the budget

- `PreB := PreT ∧ Ground none ∧ StreamPlaced ∧ P1..P5 ∧ Fits env tsBudget`.
- `tsBudget` is a closed form in `n` (the maximum height, at most `30` by `build_layout`) and `T` (the tables' count, `6`): `96 n + 224 + sc(n, 4) + 16 n + 7 + 64 T + 160 + 48 T + 7 + T (16 n + 7 + nsMax + 3 · 16 + 7 + rsv)`, with `nsMax` the largest `next_scalars` budget over the widths table. As in `VerifyLayerB`, state the parts over variables tied by `rfl` at the entry, and the running bounds as partial sums (`cA` to `cJ`), to avoid the closed-`Nat`-sum pitfall.
- P2 to P5 are facts of the layout (`Proof/Layout/LayoutOkB`) and of `verify_bus_balance`'s `forms` (built by `add_scaled` from the layout's blocks, P5's functional contracts give their Model values), owed by `walk` (42), which calls 54.

### Missing contract first: a ghost-free `Form::evaluate`

`FormEvaluateB.EvalB` is `∀ ts cs, HoldsT … (PreB env ts cs) …`. `rv_autoT` skips a callee contract with uninstantiated ghosts (`PROVING.md`), so `table_sumcheck`'s terminal loop cannot use it as is. State `FormEvaluateBG` with the ghosts chosen from memory (`HoldsT.exists_ghost`, as `Proof/Layout/FormAddG`): precondition `∃ ts cs, FormEvaluateB.PreB env ts cs regs m`, post `True` (54 needs no value); P4 is then stated over memory as `∀ k j, ∃ ts, TermDataE m (form k j) ts ∧ IdxOk ts (width k)`, and the evaluations' `cs` comes from `next_scalars`' bytes (`EListAt` of whatever they hold).

### Cut points

Reuse `TableSumcheckT`'s cut states (`E29`, `S65`, `S142`, `S203`, `S315`, `SF`), each extended with `XB := NEXT M ≤ NEXT m + c ∧ ground none`, the point's length `n`, and in the terminal loop `cursor` against P3; the parts are copied (`Ent`, `Point`, `W`, `R`, `RA`, `RB`, `RL`, `TF`, `TA` to `TE`, `Ret`), as `VerifyLayerB` did, best split across parallel workers against fixed join invariants in a `Defs` module.

## Item 3: plan for `verify_gkr_grand_products` (152) and `verify_bus_balance` (48)

### 152

- **`PreB`**: `GkrT`'s `PreT`, the ground state `none`, the stream `Placed`, `depth < 64` (48 checks `push_layout.depth < 64` before the call, `bus.rs:138`), `Fits` of `gkBudget depth`. No `LayoutOk` fact: 152 reads only `depth` and the transcript.
- **Budget**: per layer, with `ℓ = point.len() ≤ depth` and `step ≤ 2`: `grind_check` and `sample` `0`; `poly_eval` `0`; equalities' `from_iter` `96 ℓ + 224`; `sumcheck` of `ℓ` rounds of count `2^step + 1 ≤ 5`; three `next_scalars(2^step)` through the shunt (171) and the children's vector; `samples(step)` `64 step + 160`; three `multilinear_eval` through the shunt (172) and the values' vector; `concat` `16 (ℓ + step) + …`; the initial `vec![shared, shared, count]` once. So `gkBudget d = c0 + d (c1 + c2 d)`, quadratic, closed in `d`.
- **Aborts**: `alloc`'s null (`panic_nounwind_fmt`, from `AllocPost`); `grind_check`'s and `sample`'s (`grinding_bits(2) = 0` and `grinding_bits(step << last) = 0`, since `step << last ≤ 4 ≤ 8`, so the ground state stays `none`: `GrindCheckB` with `bits = 0`); `sumcheck`'s (count `≥ 3`, `eq_factors` the equalities of `ℓ` entries); `multilinear_eval`'s (each child of `2^step` entries against `y` of `step`, `ShuntEvalB`); the `do_reserve`/values' `reserve` (refuted as in `GkrT`: at most three children).
- **Loop invariant** (on `layer`, `GkrT`'s `Total.loop`): `point.len() = depth - layer`, `values.len() = 3`, ground `none`, `NEXT ≤ NEXT₀ + Σ_{done} perLayer(ℓ)`, bounded by `gkBudget depth` (monotone in `ℓ`).
- **Post**: `GkrT`'s `ResOk` plus, unless `Err`, `point.len() = depth` and ground `none` (what 48 needs for `memory_low = &point[..log_memory]` and the next grind).

### 48

- **`PreB`**: `BusBalT`'s `PreT` (or `specTC`'s), ground `none`, the stream `Placed`, the bytecode validated (`EvaluateB`'s `PosW`, from `Bytecode::new`'s post, `BytecodeNewB`), and of the layout (`LayoutOkB`, from `build_layout`): `log_memory`, `log_bytecode` at most the push depth (the push stacking contains both framework blocks: `memory_low`/`bytecode_low` slicing), every block's `log_rows` at most the depth of its side, every block's owner below the tables' count (`forms[owner][side]`), the blocks' forms' monomial columns below their tables' widths (for `Form::evaluate` in the side loop, as P4), `stack_offsets`/`bus_layout`'s depth facts (`BusLayoutB`'s post) and `Fits` of `bbBudget`, closed in the layout's sizes (`log_memory`, `log_bytecode`, the blocks' counts, at most the constants `build_layout` checks).
- **Budget**: in call order, `bus_layout` ×3 (`72 n + 106` each), `samples(16)`, `sample`, `gkBudget depth`, `next_scalars(2)`, two `next_scalar`, `try_map` (153), `from` (154, `103`), two closure-0 calls (`16 log_memory + 7`, `16 log_bytecode + 7`, D1), two `grow_one` (62), `index_mle` ×2 (`0`), `sumcheck` (16 rounds of count 3), `concat` (87), `eq_kernel(slot_point)` (`eqBudget 4`), `Bytecode::evaluate` (161), two framework calls (`55` each, D3), `from_elem::<Vec<Form>>` (160, missing), then the side loop: per block `add_scaled`, `constant`, `eq_above`, `padding_weight`, `Form::evaluate`, `reserve`/`grow_one` on `totals`. Carry it as partial sums `cA`… across `BusBalT`'s cuts (`C1Inv`, `C2Inv`, `BInv`, `LInv k`, `OInv`, `FInv`), with the side loop's invariant linear in the blocks done.
- **Aborts**: the slicing of `point` (layout facts above), `forms[owner][side]` bounds (owners below the tables' count), `Sponge::absorb`'s ground assert (every nonzero grind, the bus fingerprint's `bus_grinding_bits`, is followed by `samples(16)`), `dot(eq_kernel(slot_point), weights)` (both `16`), the closures' preconditions (D1 to D3: `LenOk` from `samples(16)` and `next_scalars(2)`), `alloc`'s nulls.
- **Missing first**: 152 (above), 160 (`from_elem::<Vec<Form>>`'s no-abort contract), `within` for 34. Split as the T proof was: (a) to `C2Inv` (grind, samples, GKR, claims, `index_mle`s); (b) to `LInv 0` (bytecode share, checked branch, framework, forms); (c) the side loop and the return.

## Not done

- 54 `table_sumcheck`: not started as a proof (scope and missing vocabulary, above).
- 152, 48: plans only, as the brief asks.
- The new preconditions' conjuncts are owed by callers not yet proved no-abort (listed above); none is discharged in Lean.

## Where to look hardest

1. `OnStackB.osBudget`/`varW` against the registers of `stack_point`'s call (`x11 = pl[8]`, `x14 = claim[16]`, `x15 = layout[168]`), and `totalB`'s closer: that the placement word read through the three saves is the entry's (`hne`, from `Owned`: below `NEXT` or at or above `top`).
2. `FrameworkB.total_rawB`: no script after `rv_autoT`; the axioms are pinned and the build passes, but check that `LenOk`'s two inequalities are exactly the two length words the template compares (`weights` at `m[a1] + 16`, `memory` at `m[a1 + 16] + 16`).
3. `ColumnClaimB.total`'s `Fits` closer: `hsh` from `Fits` alone (no `BufT` needed) and the stack saves' `NEXT` closed by `simp`.
4. The plan's claim that 54's P2 to P5 are owed by `walk` and true of every layout `build_layout` returns, in particular P3 (constraint powers' length) and P5 (`form_powers.len() = N_TREES`).

## Coordinator note (review R1)

The monomial-index fact for 54 needs no new vocabulary: `LayoutOkB.FormIdxOk`, `tablesRust_idxOk` with `LayoutOk.tables`, `FormIn`/`FormsAt` and `ESumFormB.IdxOk` exist; what is missing is three glue lemmas (memory form to `IdxOk`, preservation through `add_scaled`, lifting over `FormsAt`). `osBudget's `variables ≤ stack_log` comes from `OnStackBound.of_layoutOk`.

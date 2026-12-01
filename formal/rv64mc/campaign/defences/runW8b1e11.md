# Defence: wave 8, track B1e (MainSpecB: layout), batch 11

- Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b1e11`.
- Base `a9775fb94`. Head `5404b823b`.
- Commits:
  - `ab3acdb76` feat(formal): rv64mc's flushes_deref with no abort, a constant budget
  - `5404b823b` feat(formal): rv64mc's flushes_arith with no abort, a budget of the opcode

Paths are relative to `formal/rv64mc/`.

## Summary

| # | function | what | where |
| --- | --- | --- | --- |
| 190 | `flushes_deref` | P5's `FlushesDerefF.SpecF` with no stop, under `Fits` of the constant `DT (dJ cD sD)` | `Proof/Layout/FlushesDerefTailB` (`bcRestD`, `memRest`, `bcD`, `mcA`, `mmD`, `mcE`, `d1`..`d3`, `DT`, `pair_le0`, `MPreB`/`MPostB`, `memPreB_of`, `p193B`, `p181B`, `p167B`, `p128B`, `p103B`), `Proof/Layout/FlushesDerefB` (`cD`, `sD`, `dJ`, `PreB`, `SpecB`, `S3PreB`/`S3PostB`, `SCPreB`/`SCPostB`, `chain_eqB`, `st2_next`, `ssPreB_ofD`, `p90B`, `p86B`, `p65B`, `p41B`, `totalB`, `memPreT_raise`, `memB_lower`, `preB_lower`, `within`); `Table/BoolB1e11.flushesDerefB`, `flushesDerefW`, `flushesDerefBE`, `flushesDerefWE` |
| 188 | `flushes_arith` | P5's `FlushesArithF.SpecF` with no stop, under `Fits` of `arT (bcA (regs .x11))` | `Proof/Layout/FlushesArithJoinB` (`aT`, `pair_le_base`, `At432B`/`At264B`/`At370B`, `SMPreB`/`SMPostB`, `finB`, `sumA1B`, `sumA2B`, `addAB`, `addBB`), `Proof/Layout/FlushesArithB` (`bcRestA`, `bcA`, `mcA1`, `mcA2`, `sb0`, `sb1`, `aA1`, `aA2`, `brT`, `mmS`, `mmA`, `mmT`, `arT`, `PreB`, `SpecB`, `le_cpB`, `cols1B`, `cols2B`, `bcB`, `ss_preA`, `ss_le`, `st0_next`, `totalB`, `preB_lower`, `within`); `Table/BoolB1e11.flushesArithB`, `flushesArithW`, `flushesArithBE`, `flushesArithWE`, `ck16` |
| 175, 45, 187 | `tables`, `build_layout`, `flushes_keccak` | plan only | see Plan |

All eight `Table/BoolB1e11` flushes theorems, `FlushesDerefB.totalB`/`within`, `FlushesArithB.totalB`/`within`, `FlushesDerefTailB.p103B` and `FlushesArithJoinB.addBB` pin `#guard_msgs in #print axioms` at `[propext, Classical.choice, Quot.sound]`; `BoolB1e11.ck16` pins `[propext, Quot.sound]`. Table theorems in batch 10's two forms (every `e₀.lowerHeap h` with `hend`; plain `env` through `Env.raise` under `hlo`).

## Decisions

### D1. `flushes_deref`: `FInv` is from `Flushes::default()`, after entry (`pair_le0`)

- **What.** The `Flushes` is built at label 90, after the two sums, so `FInv env m0 a N M` has `m0` the state at `Flushes::default()` (`At`'s `hm0 : NEXT m ≤ NEXT m0`). `FlushesSetB.pair_le` gives `pairBudget + 6 NEXT(m0) ≤ 6 N + 446`; `pair_le0` weakens `NEXT m0` to `NEXT m` (entry), so the `FlushesJumpTailB.fitX`/`nextX` recipe applies unchanged with the heap used since entry.
- **Budget.** `dJ c s = 1927 + (c + s)` by label 128: first sum's `col` and four `prod`s `342` (`k0a`..`k0e`), `memcpy` `0` (`MemcpyN`, `st2_next`), the chain's sum `c` (`k1a`), `col` + two `prod`s `202` (`k1b`..`k1d`), the second sum `s` (`k2a`), `state_step` `946` (`ssFit`: `self` empty, `pair ≤ 446`), `alloc` `127` (`alFit`), five `col`s `310` (`at103`). Then `DT j1 = FlushesJumpTailB.jTot j1 bcD mcA mmD mcE`: `bytecode` (count 13, opcode 3), `memory_cols` (`prod 1 2 0`, 10), `memory` (`prod 7 3 0`, 11, `[s0, s1]`), `memory_cols` (`prod 1 4 0`, 12), a `prod` after each but the last. Same order as `flushes_jump`'s tail, so `jTot`, `jt0`..`jts3` are reused.
- **Closed sums.** The parts are over variables `c`, `s` (`hcD : cD = c`, `hsD : sD = s`, discharged by `rfl` in `totalB`); the chain's `chainBudget` reads memory and is turned into `cD` by `chain_eqB` from `chain_eq` (both tags 1, ranges `0..3`, `0..2`).
- **`memory`.** New no-abort wrapper `MPreB`/`MPostB` (functional post, bound, `Grows`) and `memB_lower` (as `mcB_lower`, with `memPreT_raise` using `BytecodeB.sliceFT_raise`). Index shifts as batch 10 (`hretK_19 → _20` for `ColAB`/`ProdAB`/`AllocW`; memcpy's bound is `hret1_19`, code `_20`).

### D2. `flushes_arith`: the budget is a function of the opcode; `pair` bounded through `Base`

- **What.** `bytecode`'s budget reads the opcode (`gpowRust o`, `sfx o ops`), so `PreB`'s `Fits` is of `fun regs _ => arT (bcA (regs .x11))`. The two call sites (`tables` 64, 87) pass opcode `0` and `1`, so each owes a closed constant.
- **`pair`.** The arith proof carries `Base` (`self`'s footprint at or above `NEXT` at entry), not `FInv`. `pair_le_base`: with `buf_lt` (a buffer below `NEXT` now) and `cap_le`, `pairBudget R M + 6 NEXT m ≤ 6 NEXT M + 446` (needs `NEXT m ≤ NEXT M`, `Base`'s `MemOk`). This bound uses the current `NEXT`, so `fitX'`/`nextX'` take `N = n`.
- **Budget.** `arT b = aT (step (step 1353 b) mcA1) mcA2 brT mmT`; `1353` = `state_step` `946` + `alloc` `127` + three `col`s and two `constant`s `280` (`hX76`, then `bcB`'s two `constant`s). `aT D3 c2 br mm = step D3 (c2 + br) + mm + pb(step D3 (c2 + br))`: the second `memory_cols`, then the branch (`br`), then the join's `prod` and `memory`. Both branches are charged (`brT = sb0 + sb1 + (124 + aA1 + 124 + aA2)`, `mmT = mmS + mmA`), an over-approximation that keeps one budget for both paths; `At432B` carries `memRest … [r0, r1] ≤ mm` from each branch (`mmS_le`, `mmA_le`).
- **Parts.** Generic in the budgets (`b`, `m1`, `c2`, `br`, `mm`, `s0`, `s1`, `a1`, `a2`), each tied by an equation proved `rfl` in `totalB` (`hb : bcA (regs .x11) = b` turned into `bcRestA 12#64 (R .x18) = b` by `h18`; `add`'s ghost budget unified with `aA1`/`aA2` by delta through `fitA`/`bndA`). `add` through `FormAddGB` (its `Fits` inside the `Hide`), `col` in the branch through `ColBF` (code index `21 → 22`), the sums through `SumMapB` (lane indices `< 2` by `decide`).
- **`NEXT` across stack stores.** `cpv`, `shf`, `sha`, `cpB`, `st0` write only the stack or the block below `NEXT`: `cpv_ok`'s `hnc`, the stores' keep lemmas at `env.nextAddr` (`g1`/`g2`/`g`), `le_cpB`, `st0_next`. Where the executor presents the store chain unfolded, the bound is stated over the folded term and passed by defeq (`hX'`, `hX1`, `hX2`, `hX3`).

## New `Pre` conjuncts: which call-site fact discharges each

`python3 campaign/scripts/sites2.py flushesDeref` / `flushesArith`: one site of 190 (`Verifier/Layout/Tables` 127) and two of 188 (`Tables` 64 with `x11 = x12 = 0`, 87 with `x11 = x12 = 1`). Each owes `Fits` at the call: `NEXT + DT (dJ cD sD)` (190) and `NEXT + arT (bcA 0#64)`, `NEXT + arT (bcA 1#64)` (188) at most `heapEnd`. Not discharged (175 not done); all three are closed constants, so `tables`' budget is a sum.

## New `Post` conjuncts: which caller uses each

No new functional post. `flushesDerefW`, `flushesArithW` (and `…WE`) add `NEXT' ≤ NEXT + budget`, for `tables` (175). Inside the batch: `BoolB1e9.bytecodeW`, `BoolB1e8.memoryColsW`, `BoolB1e8.memoryW` (through `memB_lower`), `BoolB1e7.stateStepW` (through `FlushesSetB.ssB_lower`), `BoolB1e6.sumChainW`, `BoolB1e5.sumArr3W`, `BoolB1e5.sumMapW`, `BoolB1e5.formAddW` (through `FormAddGB.specGB_of`), `BoolB1a.memcpyN`, `BoolB1a.allocW`, `BoolB1e.colW`/`prodW`/`constantW`.

## Evidence

```
campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.FlushesDerefTailB Rv64mc.Proof.Layout.FlushesDerefB Rv64mc.Table.BoolB1e11
-> rc=0, Build completed successfully (6448 jobs).   (before ab3acdb76)
campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.FlushesArithJoinB Rv64mc.Proof.Layout.FlushesArithB Rv64mc.Table.BoolB1e11
-> rc=0, Build completed successfully (6452 jobs).   (before 5404b823b)
```

- Warnings: 4 in each log, the existing `Proof/Field/Reverse.lean` and `ESumBlockT.lean` module-system notes; none from the new modules.
- `lean-check.sh` (warnings as errors), no message: `FlushesDerefTailB` 16 s, 4.9 GB; `FlushesDerefB` 13 s, 5.1 GB; `FlushesArithJoinB` 16 s, 4.9 GB; `FlushesArithB` 16 s, 5.0 GB; `Table/BoolB1e11` 2.4 s, 5.5 GB.
- No `maxHeartbeats` or `maxRecDepth` option in any new file. `grep -n "sorry\|admit\|native_decide\|bv_decide\|implemented_by\|^axiom\|trace_state\|—\|–\|maxHeartbeats"` over the five new files is empty; no line over 120 characters (Python `len`).
- Docs: `README.md` (`Proof/` bullet: `FlushesDerefB`, `FlushesDerefTailB`, `FlushesArithB`, `FlushesArithJoinB`; `Table/` list: `BoolB1e11`); `notes/total-status.md` "No-abort contracts" rows for 190 and 188. `git status` clean.

## Plan (not done)

### `tables` 175

- Callees (`TablesT.total`): `flushes_keccak`, `from_elem` (`FromElemB`), `memset`, `keccak_f`, `memcpy` (keep `NEXT`), `slice_index_fail` (refute), `alloc` (`AllocW`; the null branch refuted from `AllocPost` as in `FlushesJumpB.p70B`), `flushes_arith` ×2, `flushes_set`, `flushes_deref`, `flushes_jump`, `panic` (refute). Every no-abort contract now exists but `flushes_keccak`'s.
- Budget: a closed constant, the sum in call order of `keccakB` (to come), `from_elem`'s `64 n + 160` at its `n`, `alloc`'s block, `arT (bcA 0#64)`, `arT (bcA 1#64)`, `setB bcR mcR`, `DT (dJ cD sD)`, `JT (jJ aN1 aN2 aF1 aF2)`. No `pair` budget at this level: each `flushes_*` builds its own `Flushes`. State it over variables (one per callee budget, tied by `rfl` at the entry), as here.
- Parts: `TablesT.Head`, `Loop` (25 passes, stores only: `NEXT` kept, carry the bound unchanged in `LInv`), `Rounds` (the five `flushes_*` calls, each `…W` giving `NEXT' ≤ NEXT + B`), `Tail` (copies into the result buffer: below `NEXT`, keep it). Pre: `PreT` and `Fits` of the constant.

### `build_layout` 45

- Callees include `tables` (175), `column_kappas` 181, `stacked_blocks` 186, `stack` 182, `bus_layout` 150, `keccak_shape`, `count_columns` and allocation. All but 175 have no-abort contracts with budgets (batches 1 to 3). Its error returns (`log_memory`, `rows`, `log_bytecode` range checks) are `Err` paths, not aborts.
- Budget: a function of the announced sizes through `column_kappas`' `47 + t (3680 t + 4157)` (`t = 6`, closed), `stacked_blocks`' and `stack`'s budgets at the placements' count, `bus_layout`'s, plus `tables`'. The outer loop (`OuterStmt`) over the six tables and the inner one over count columns need `NEXT` in their invariants (`OInv` with a bound linear in the passes done), as `ColumnKappasB`'s `XB`.
- `LayoutOk` (batch 1's plan) is what later tracks read from the result; it needs P5's functional posts for 181/186/182/150 (`columnKappasRust`, `stackedBlocksRust`) and `tables`' value (a functional `tables`, not yet stated).

### `flushes_keccak` 187: what its no-abort contract needs

- A functional contract first (`FlushesKeccakF`, P5): the parts read the `Flushes`' value only for `FInv`-style footprint; but `bytecode`, `memory`, `memory_if`, `layout_limb` budgets are functions of the `Form`s passed (`ccBudget` over the Model values), so their arguments' Model values must be known at each call, which only a functional run gives. Without it, a no-abort contract would need a size bound on every `Form` built (terms' lengths), which no current post states.
- Loops: the outer (passes, label 439) and inner (cells, label 517) loops have fixed trip counts (the Keccak state's lanes), so the budget is a closed sum `outer × (prefix + inner × body)`; each loop invariant must carry `NEXT ≤ NEXT₀ + k · per-pass` and `FInv` (or `Base`) for `pair`'s bound at each push, which grows with the heap used (`6 d + 446` per call, quadratic over the loop: the bound is still a closed constant, `Σ_k pb(d_k)`).
- `layout_limb` (209, `LayoutLimbB`) and `memory_if` (210, `MemoryIfB`) have no-abort contracts; `state_step`, `alloc`, `col`, `prod`, `bytecode`, `memory` too.

## Not done

- 175 `tables`, 45 `build_layout`: plan above; budget spent on 190 and 188.
- 187 `flushes_keccak`: no functional contract yet (P5); see the plan.

## Where to look hardest

1. `FlushesArithJoinB.pair_le_base`: that `FFoot`'s first two disjuncts are exactly the buffers, and that `buf_lt` puts them below `NEXT` of the same memory the budget reads (`pairBudget R M` reads `M`).
2. `FlushesArithB`'s branch accounting: `aT`'s split (`c2 + br` in one `step`, so the second `memory_cols` and the branch share the `pb D3` charge, and the join's `prod` is the step's `70`); that `sumA2B`/`addBB` hand `At432B` a bound `≤ D3 + c2 + pb D3 + br` and `memRest … ≤ mm`.
3. `FlushesDerefB.p41B`: `memcpy`'s bound `hret1_19` is over `NEXT M` (the executor folds `st1`), then `st2_next`.
4. `FlushesDerefB.dJ`'s `1927 = 342 + 202 + 946 + 127 + 310` against the calls each part makes, and `FlushesDerefTailB`'s `bcD = bcRestD 13#64 3#64` against `fl1 = bytecode fl0 0 13 3 ops`; `mcA`'s `10`, `mmD`'s `11`, `mcE`'s `12` against `p167F`, `p181F`, `p193F`.
5. `FlushesArithB.bcB`: `hb'` relies on `bytecode`'s registers `x11 = 12#64`, `x12 = R .x18` by defeq of the executor's register file.

# Defence: wave 8, track B2c (MainSpecB: the bus), batch 3

- Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b2c3`.
- Base `4de1c65f8`. Head `00ee43918`. Diff `4de1c65f8..00ee43918`.
- Commits:
  - `69d07fae0` feat(formal): rv64mc's next_scalars (44) and the children's shunt (171) with their errors stated
  - `67534d53c` feat(formal): rv64mc's multilinear_eval (90) and the values' shunt (172) with their errors stated
  - `00ee43918` feat(formal): rv64mc's verify_gkr_grand_products with three values (152)

Paths are relative to `formal/rv64mc/`. Item 1 (review R1-1 of batch 2) is done; item 2 (`table_sumcheck` 54) is not started. Four sub-agents wrote parts against interfaces I fixed: `NextScalarsBE` + `ShuntScalarsBR` + `Table/BoolB2c3N`; `MultilinearEvalEBE` + `ShuntEvalBR` + `Table/BoolB2c3E`; `GkrBV/Children`; `GkrBV/Values`, `ValuesLoop`. I wrote `GkrBV/Defs`, `Fin`, `Head`, `Entry`, `Products`, `Tail`, `GkrBV.lean`, `Table/BoolB2c3`, the ledger rows and README entries.

## Summary

| # | function | new contract | where |
| --- | --- | --- | --- |
| 44 | `next_scalars` | `specBE`: `PreB` to `PostBL ∧ ErrOk` (an `Err`'s error word is not `usize::MAX`) | `Proof/Transcript/NextScalarsBE`, `NextScalarsBE/Loop`; `BoolB2c3N.nextScalarsBE` |
| 90 | `multilinear_eval::<E>` | `specBE`: `PreB` to `ErrOk` (tag not `0` → error word not `usize::MAX`) | `Proof/Multilinear/MultilinearEvalEBE`; `BoolB2c3E.multilinearEvalEBE` |
| 171 | children's shunt | `specBR`: `PreBR` (`PreB` ∧ slot apart from residual) to `PostBL ∧ ResOkS` | `Proof/Bus/ShuntScalarsBR`; `BoolB2c3N.shuntScalarsBR`, `shuntScalarsWR` |
| 172 | values' shunt | `specBR`: `PreB` to `PostT ∧ ResOkE` | `Proof/Multilinear/ShuntEvalBR`; `BoolB2c3E.shuntEvalBR`, `shuntEvalWR` |
| 152 | `verify_gkr_grand_products` | `specBV`: `GkrB.PreB` to `PostB ∧ ValLen` (unless `Err`, `len(m'[a0+56]) = 3`) | `Proof/Bus/GkrBV`, `GkrBV/*`; `BoolB2c3.verifyGkrBV`, `verifyGkrWV` |

No existing file changed except `README.md` (Proof bullet, Table list) and `notes/total-status.md` (five rows appended as the last rows of "No-abort contracts", after the 146 row, before the notes). No existing statement changed.

## Decisions

### D1. The four steps of R1-1, as planned, with one deviation (171's precondition)

- **What.** (1) `ErrOk` for 44 and 90; (2) `ResOkS` (171) and `ResOkE` (172): where the shunt returns `None` with its range/slice not exhausted, the residual's first word is not `usize::MAX`; (3) `GkrBV.DInvB := GkrB.DInvB ∧ (k = 3 ∨ residual ≠ -1)` (residual at `top - 168 = sp + 0xf8`), `TInvB := GkrB.TInvB ∧ x23 = 3`, `OInvB := GkrB.OInvB ∧ x23 = 3`, `FInvB := GkrB.FInvB ∧ ValLen`; (4) `specBV`.
- **Why the error words.** 44: the exit (end of template `c1`) loads its local residual (`sp + 8`, initialised `-1`) into `x12`, branches `eq x12 -1 → Ok`, else stores `(-1, x12, x10)`: the error word is `x12 ≠ -1` by the branch (`fin_okBE`). 90: the sizes check's failure (label 104) sets `x10 = 0` and stores it at `slot + 8` with tag `1`; the `Ok` stores tag `0` (`err_okE` takes `R .x10 = 0`, `fin_okE` the tag). The functional route (`HoldsT.and_both` with `MultilinearEvalEW.FnT`) was rejected: its precondition needs the slices as lists and `env.Live`, which `PreB` does not give.
- **Deviation (finding, 171).** `ResOkS` is false under `ShuntScalarsB.PreB`: `ShuntScalarsT.PreT` does not make the slot (`x10`, 24 bytes) apart from the residual (`m[x11+32]`, 16 bytes), and on the `Err` path the shunt stores the residual first and the `None` niche `-1` into `slot + 0` last; with the two aliased, `m'[residual] = -1` with `None` and `start < end`. So `specBR` is under `PreBR := PreB ∧ Apart (regs .x10) 24 (m.getMem (regs .x11 + 32#64)) 16`, with `preBR_lower` for `HoldsT.within`. 172's shunt has the same aliasing, but there `ResOkE` survives it (the `None` tag stored last is `0`, not `-1`; `fin_okR` splits on the aliasing).
- **How 152 is restated.** The namespace `GkrBV` opens `GkrB` and redefines `SsW`, `SeW`, `DInvB`, `TInvB`, `FInvB`, `OInvB`; Lean's resolution prefers the current namespace, so copies of `GkrB`'s part proofs read the new definitions. Every part taking `hfin` had to be restated (an `Ok` state of the old `FInvB` need not satisfy `ValLen`): `ent_okBP`, `hd_okB`, `pr_okB`, `pe_okB`, `prod_okB`, `va_okB`, `vl_loopB`, `val_okB`, `tl_okB`, `err_okB`, `okr_okB`, `fin_okB`; the children (`ch_okB`) for the new `DInvB`. Head, products and entry are verbatim copies (`hfin`'s type only); the depth-`0` `Ok` (entry) has `x23 = 3` from label 404.
- **Products** (`prod_okBV`): `k = 3` gives `GkrB`'s products at `k = 3` (so `GInvB … 3`); otherwise the residual is an error and the check at label 202 (`ne residual x19 → 425`) takes the error path, the fall-through refuted by the branch fact (`rv_symT stop [850, 408]`).
- **Values** (`val_okB`, `GInvB … 3`): the first shunt call's `None` (label 367) has the cursor `q ≠ q + 72`, so the residual is an error and the `x23 = 0` path to 378 is unreachable (`va_okB` no longer takes `hT`); in the loop, `None` with `t + 1 ≠ 3` likewise errors, so 378 is reached with `x23 = t + 1 = 3`.
- **Tail**: `x23 = 3` carried in the executor's register equalities through `concat` (a saved register) to `OInvB`.

### D2. Budgets (satisfiability)

All budgets are the existing ones, unchanged: `nsBudget` (44), `mleBudget` (90), `shuntBudget` (171, `≤ bSs = 1443` at count `≤ 4`, `GkrB.ss_le`), `shBudget` (172, `≤ bSe` at lengths `≤ 4`, `≤ 2`), `gkBudget` (152, `GkrB.gk_lt`: below `2^30` for `depth < 64`; part of 48's `Fits`, as in batch 2). No new budget function, so no new satisfiability lemma.

## New `Pre` conjuncts: which call-site fact discharges each

- 171's `Apart slot residual`: 152's two calls (`sites2.py`: slots `sp + 0x108`, `sp + 0x120`, residual `sp + 0xf8`): `GkrBV/Children.ss_sealedB`'s new hypothesis `apSR` (`kS + 24 ≤ 248 ∨ 264 ≤ kS`), closed by `omega` at `kS = 264, 288`. 171 has no other caller.
- 44, 90, 172, 152: preconditions unchanged (`NextScalarsB.PreB`, `MultilinearEvalEB.PreB`, `ShuntEvalB.PreB`, `GkrB.PreB`).

## New `Post` conjuncts: which caller uses each

- 44 `ErrOk`: 171's `ResOkS` (`ShuntScalarsBR.sealedR`, through the sealed `ErrAt` at the call's slot `top - 112`).
- 90 `ErrOk`: 172's `ResOkE` (`ShuntEvalBR.cur_okR`, the error branch's copy of `slot + 8`).
- 171 `ResOkS`: 152's `GkrBV.DInvB` (`GkrBV/Children`, `c1_okB` with start `0`, `ch_loopB` with start `k`, end `3`).
- 172 `ResOkE`: 152's `va_okB` (refutes the empty path) and `vl_loopB` (`t + 1 = 3` at the exit).
- 152 `ValLen`: 48's side loop bounds check `tree_values[side]` (`VerifyBusBalance` 812 → 940, `panicBoundsCheck`), owed by 48's no-abort proof, not yet written.

## Evidence

```
export LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots
campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Bus.GkrBV Rv64mc.Table.BoolB2c3 \
  Rv64mc.Table.BoolB2c3N Rv64mc.Table.BoolB2c3E
-> rc=0, Build completed successfully (6088 jobs)   (runW8b2c3/me/b4.log; after the last source change)
```

- Only warning in the log: the existing `Proof/Field/Reverse.lean` module-system note.
- `lean-check.sh` (warnings as errors) rc 0 on every new file (workers' and my logs under `runW8b2c3/{nsr,mle,ch,val,me}/`), peaks at most 4.73 GB (the one-file `NextScalarsBE` hit the 5 GB cap, hence the split into `NextScalarsBE/Loop`).
- `grep` for `sorry|admit|native_decide|bv_decide|implemented_by|^axiom|—|–` over the 18 new Lean files: empty. No line over 120 characters (Python `len`).
- Heartbeats, measured with `#count_heartbeats in` in scratch copies (sub-agent `nsr`), set at about 1.5x: `NextScalarsBE/Loop.loopBE` 885531 → `maxHeartbeats 1300000` (source `NextScalarsB.loop` had 800000, which the copy exceeds); `NextScalarsBE.first_okBE` 406315 → 600000. Each has a reason comment. No other raise.
- `#guard_msgs in #print axioms` pins `[propext, Classical.choice, Quot.sound]` on `totalE` (44, 90), `totalBR` (171, 172), `GkrBV.totalB`, `lp_loopB`, every restated part, and the Table theorems `nextScalarsBE`, `shuntScalarsBR`, `shuntScalarsWR`, `multilinearEvalEBE`, `shuntEvalBR`, `shuntEvalWR`, `verifyGkrBV`, `verifyGkrWV`.
- Table hypotheses: `hnext`, keccak tables, clmul table, `Scaled::new`'s divisor, `from_iter`'s bound: all in the legend.

## Not done

- **Item 2, `table_sumcheck` 54**: not started. Reason: item 1 needed the four-step chain across five functions (the `next_scalars` copy alone needed a module split and two measured heartbeat raises) and the session's budget went there; 54 is a port of `TableSumcheckT`'s 15 parts (4166 lines) plus a `PreB` with P1 to P5 that is still to be designed. Ready for it: `FormEvaluateBG`, `FormIdxGlue` (batch 2). Plan unchanged from batch 2's defence, including R1-N3: carry `buildLayoutRust_idxOk`'s block-coordinate fact as a field beside `LayoutOk` from `build_layout`'s contract, so 54 never needs the `buildLayoutRust` equation.
- 152's `ValLen` and 171's new `Apart` are consumed or discharged inside this batch except `ValLen`'s use at 48, which is not yet no-abort.

## Where to look hardest

1. D1's finding on 171 (`ShuntScalarsBR.PreBR`): that the aliasing makes `ResOkS` false under `PreB`, and that `apSR` at 152's calls is right (`sp + 0x108`/`0x120` against `sp + 0xf8`).
2. Name resolution in `GkrBV`: that each restated part reads `GkrBV`'s `FInvB`/`DInvB`/`TInvB`/`OInvB`/`SsW`/`SeW` (a part still on `GkrB`'s would not compose in `GkrBV.lp_loopB`, which builds), and that `GkrBV.SsW`/`SeW`'s inline residual predicates are definitionally `ShuntScalarsBR.ResOkS`/`ShuntEvalBR.ResOkE` with `PreBR` (`BoolB2c3.verifyGkrBV` builds from `shuntScalarsWR`, `shuntEvalWR`).
3. `prod_okBV`'s residual branch (two steps to 850) and `va_okB`'s dropped `hT`.
4. The heartbeat measurement of `loopBE` (taken under a finite 3200000 limit; `maxHeartbeats 0` did not finish in 10 minutes).

## Coordinator note (review R1)

Clean. 172 survives aliasing only because memory is word-addressed and its error path skips the `slot+8`/`slot+16` stores. `PreBR`'s `Apart` is stronger than needed (residual ≠ slot would do), met at both sites. What 48 owes is in the note after the no-abort table.

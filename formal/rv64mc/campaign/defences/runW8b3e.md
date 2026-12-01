# Defence: wave 8 track B3e (MainSpecB: `table_sumcheck`'s row points with no abort)

- Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-boolb-b3e`.
- Base `50e72d618`, head `9ab15e95b`, diff range `50e72d618..9ab15e95b`, one commit: `9ab15e95b feat(formal): rv64mc table_sumcheck's rows' points with no abort (wave 8 track B3e)`.
- Files (new): `Rv64mc/Proof/Bus/TableSumcheckBP.lean`, `Rv64mc/Proof/Bus/TableSumcheckBP/{Defs,Rows,Push,Mid1,Mid2,Ret,Loop}.lean`, `Rv64mc/Table/BoolB3e.lean`. Edited: `README.md` (`Proof/` bullet, `Table/` list), `notes/total-status.md` (one row at the end of the no-abort table), `notes/walk-obligations.md` (one bullet in "No abort").

## Item 1: a no-abort contract of `table_sumcheck` (54) with the rows' points, under `PreB` alone

### D1. The contract: `specP`, `PostP := PostB ∧ RowsLenP`

- **What.** `TableSumcheckB.PtX env regs m M RP n`: for `j < n`, row `j`'s point vector (the header at `RP + 48 j`) has `hN regs m j` elements (the `j`-th height word at `a3`, read in the entry memory) and its buffer is `Placed` for `16 hN j` bytes. `RowsXP := RowsX ∧ PtX`. `RowsLenP env regs m m'`: unless `sret` holds `Err` (`-1`), `vecLen sret = min nT nH` and `RowsXP` at `vecPtr sret` for `min nT nH` rows. `specP := HoldsT (PreB) (PostB ∧ RowsLenP) Out`; `totalP`, `withinP` (budget `tsBudget`, unchanged). `PreB` is `TableSumcheckB.PreB` verbatim (no functional precondition). Table: `BoolB3e.tableSumcheckP`, `tableSumcheckPW`; `BoolB3e.tsLt` restates `ts_lt` for the budget.
- **Why this shape.** The brief asks for `RowsPt` under `PreB` alone. `RowsPt` is stated over functional ghosts (`tables : List TableRust`, `heights`), which `PreB` does not have; so the contract states the same facts in memory terms (`hN j`, `opN j`, as `RowsLen` does for the values) and `rowsPt_of_lenP` turns `RowsLenP` into `RowsPt tables heights` for any Model lists the entry memory holds (`tables.length = nT`, `heights.length = nH`, `heights.getD j 0 = hN j`, `(tables.getD j default).opcode = opN j`; `TableRust.width` is `tableWidthsRust.getD opcode 0 = wOf`). The point's `Placed` is added because `walk`'s S5 clones the points; `RowsW` (B3d) does not ask it, so it costs callers nothing.
- **Claims.** Budget `tsBudget = ts (eqN) (nT) (nF)`, identical to `TableSumcheckB.specB`'s, below `2^30` at the image's shape (`BoolB3e.tsLt`: `e < 64`, `t ≤ 6`, `f ≤ 3`, axioms `[propext, Quot.sound]`). It is the `table_sumcheck` share of `walk`'s `Fits` (B3d's `cS4 = 3·10^6` covers `ts e 6 3` for `e < 64`); nothing compounds, as before.
- **Evidence.** `#guard_msgs` pins `[propext, Classical.choice, Quot.sound]` on `ra_okP`, `rows_okP`, `tb_okP`, `mid_okP`, `ok928_okP`, `z481_okP`, `z312_okP`, `totalP`, `withinP`, `BoolB3e.tableSumcheckP`, `tableSumcheckPW`; `[propext, Quot.sound]` on `rowsPt_of_lenP`, `BoolB3e.tsLt`.

### D2. How the points are carried: `RowsXP` in place of `RowsX`, four keep lemmas

- **What.** Every invariant from the rows' loop head to the return that carried `RowsX` is restated with `RowsXP` (`L5P`, `S264P`, `S270P`, `S312P`, `S481P` in `Defs`; `L6P`, `S349P`, `S427P`, `MidOkP` in `Defs`; `PMP`, `S349XP`, `S372P` in `Mid1`; `L7P`, `S426P`, `MidOkXP` in `Mid2`; `S315P` in `Loop`; `SFP`, `PostKP`, `RowsLenP` in `Ret`), and each part proof is `TableSumcheckB`'s/`TableSumcheckBL`'s with the names mapped (`gen.py` in the run directory: `RowsX` to `RowsXP`, `rowsX_keep` to `rowsXP_keep`, `PMB` to `PMP`, `*_okB`/`*_okL` to `*_okP`, ...). `PtX` gets the same four keep lemmas as `RowsX` (`PtX.keep` for `RowsX.keep` and `rowsX_keep`, `ptX_keepR` for `rowsX_keepR`, `PtX.push` for `RowsX.push`), with the header at `RP + 48 j` instead of `RP + 48 j + 24`; `RowsXP.keep`, `rowsXP_keep`, `rowsXP_keepR`, `RowsXP.push` pair them, with the same argument lists, so the copied proofs needed edits only where they read `RowsX` itself (`hRX t` became `hRX.rx t` in `tb_okP`, `l7P`) and where the point is made.
- **Why.** No existing invariant carries the points' lengths (`RowsOk` keeps the headers `VecT`, not their values), and nothing in `TableSumcheckB`'s terminal-loop parts gives a frame fact from which they could be recovered after the loop: the continuation in `MidOk` is quantified over every `S427B` state. So the terminal loop is restated too, not only the rows' loop. `RowsXP` is a `def`, so anonymous-constructor patterns and `PLift` bundles in the copied proofs treat it as one hypothesis, as they did `RowsX`. The parts before the rows (`ent_okB`, `pt_okB`, `w_okB`) and every helper lemma are reused from `TableSumcheckB`.
- **Where the point is made (the new reasoning).**
  - `ra_okP` (`Rows.lean`): `S264P` adds `(R .x20).toNat = hN regs m k ∧ Placed env M Qp (16 hN k)`. `x20` is the height loaded from `R .x11 = a3 + 8k` (`h11`), equal to the entry's word by `hN_at` (below the entry's `NEXT`, `Shape.hLow`). `Qp` is `8` when the height is `0` (`Placed` of `0` bytes: `8 ≤ 0x10000000 ≤ NEXT`, `Windows.next_ge`), else `alloc(16 h)`'s block with `Qp + 16 h ≤ NEXT` (`q2`, already in the proof for `PQ`).
  - `rb1_okP`: no store between 264 and 270, the two facts pass through.
  - `rb2_okP` (`Push.lean`): the push writes `(h, Qp, x20)` at the new row's `+0, +8, +16` (`push6`), so `PtX.push` with `w2 = R .x20` (`h20`) and `w1 = Qp` (`Placed` at `M` lifted to `next_scalars`' result memory by `hn1`, `NEXT` no lower).
  - `r0_okP`: no rows, `RowsXP.zero`.
- **Claims.** No other proof step changed meaning; the terminal loop's and the returns' parts carry `RowsXP` exactly where they carried `RowsX`.

### D3. Heartbeats

- **What.** Two raises, both inherited from the copied parts and re-measured: `ta_okP` (`Mid1.lean`, `set_option maxHeartbeats 360000`), `rb2_okP` (`Push.lean`, `440000`). Reason comments kept (one executor run each, with the refuting facts / the rows' values and points carried through it).
- **Evidence.** Scratch copies with `#count_heartbeats in` (under a `2000000` cap), checked by `lean-check.sh`:

```
ta_okP:  Used 239689 heartbeats, which is less than the current maximum of 2000000.   -> 360000 (1.50x)
rb2_okP: Used 292042 heartbeats, which is less than the current maximum of 2000000.   -> 440000 (1.51x)
```

(`rb2_okB`'s copied `430000` was 1.47x of the new use, so it was raised to 440000.) Both uses are in the commit message.

### Pre at the call site, Post users

- `python3 campaign/scripts/sites2.py tableSumcheck`: one site, `Verifier/Walk 284` (`a0 = sp + 0x2c0`, `a1 = x15`, `a2 = [sp + 0x210]`, ...). `PreB` is `TableSumcheckB.PreB` verbatim, owed by `walk` as for `BoolB2c4.tableSumcheckB` (the note after the no-abort table in `notes/total-status.md`: `Shape`, the ground tag, the stream `Placed`, `Fits tsBudget`). No conjunct is added.
- Post users (`walk`, not written; B3d's `I285B`/`I524B`): `RowsW` asks six rows, row `j`'s point `l.tableLogHeights.getD j 0` long, values `BusBalB.wOf j` long and `Placed`. From `RowsLenP`: the count `min 6 6 = 6`; the values' length and `Placed` from `RowsX` (`wOf (opN j)`, with `opN j = j` from the `TABLES` argument); the points' length `hN j`, which is `l.tableLogHeights[j]` by `walk`'s argument `a3` (its `table_log_heights`, `PreR`'s `UsizesAt`). Those two mappings are `walk`'s, recorded in `notes/walk-obligations.md` (new bullet after the `Walk 568` one). The points' `Placed` serves S5's clones; `rowsPt_of_lenP` serves a caller that states things over Model lists.

## Item 2: the `split_at` panic at 506

- **What.** Nothing added to 54's contract.
- **Why.** 506 is label 253 (`x10 <u x24` to 734, `slice_index_fail`), right after `powers` returns and before `table_sumcheck` is called (template: label 252 loads `x10 = [sp + 0x3c0]`, the powers' length; the call is at label 284). It is refuted by `WalkT.I252`'s `M[top - 304] = x24 + 3` (`sp + 0x3c0 = top - 304` with `walk`'s 1264-byte frame) and `I252B`'s `x24 = Σ N_CONSTRAINTS` (small, so `x24 + 3` does not wrap). Not a fact about 54's result; recorded in the same `walk-obligations.md` bullet.

## Evidence (builds)

From `formal/rv64mc`, `export LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots`:

```
$ campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.BoolB3e > final.log 2>&1; echo rc=$?
rc=0
Build completed successfully (6748 jobs).
  Built Rv64mc.Proof.Bus.TableSumcheckBP.Ret (5.1s), Push (12s), Mid1 (14s), Loop (5.7s), Mid2 (19s),
  Rv64mc.Proof.Bus.TableSumcheckBP (5.5s), Rv64mc.Table.BoolB3e (1.5s)    (Defs, Rows built earlier in the same tree, rc 0)
$ grep -n "error\|warning" final.log | grep -v "Field/Reverse\|ESumBlockT"
(nothing)
```

Per file, `campaign/scripts/lean-check.sh <file> 1800 16` (it passes `-DwarningAsError=true`): `Defs` 2.7 s, `Rows` 12.6 s, `Push` 12.1 s, `Mid1` 14.1 s, `Mid2` 16.8 s, `Ret` 5.7 s, `Loop` 6.0 s, `TableSumcheckBP` 6.0 s, peaks at most 5 GB. No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`; lines at most 120 characters and no en or em dash in the new files and the added note lines (checked by a character count).

## Not done

- Nothing of the list is left. Not in scope and not done: `walk`'s own mapping of `hN j` to `l.tableLogHeights[j]` and of `opN j` to `j` (owed by `walk`'s `S4B`, recorded in `walk-obligations.md`); the duplication between `TableSumcheckBL` and `TableSumcheckBP` (the former is now implied by the latter's post) is left for a golf pass, since `BoolB3b.tableSumcheckL`/`LW`/`LF` are existing statements.

## Where to look hardest

- `PtX.push` and `ptX_keepR` (`Defs.lean`): the point's header is the row's first 24 bytes (`+8` the pointer, `+16` the length), against `push6`'s words `w1`, `w2` and `rb2_okP`'s `(w1 := Qp) (w2 := R .x20)`.
- `ra_okP`'s two new goals: the height-`0` branch (`Qp = 8`, `Placed` of `0` bytes from `Windows.next_ge` and `NEXT` monotone) and the allocation branch (`q2`).
- `S264P`'s added conjunct is about `R .x20` (a register) and `M` (memory); `rb1_okP` passes it unchanged (no store, `x20` not written between 264 and 270), `rb2_okP` reads it at the push.
- `rowsPt_of_lenP`'s hypotheses: they are the facts `walk` must give to use `RowsPt`; check they are the memory/Model correspondence `PreR` provides (`UsizesAt` for the heights, `TableAt` for the opcodes).

# Defence: wave 8, track B1e (MainSpecB: layout), batch 17

- Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-boolb-b1e17`.
- Base `068d46938`. Head `257e25dc8`.
- Commit: `257e25dc8` feat(formal): rv64mc build_layout's no-abort budget below 2^30

Paths are relative to `formal/rv64mc/`.

## Summary

| item | what | where |
| --- | --- | --- |
| 1 | `build_layout` (45)'s budget `blBud c`, `c = min(rows, 6)`; the caller's bound `RowsB` (at least six rows); `blBud c < 2 ^ 30` for every `c ≤ 6` | `Proof/Layout/BuildLayoutBudB`; `Table/BoolB1eFits.buildLayoutFits` |
| 2 | `build_layout` with no abort | not done: blocked by two callees with no no-abort contract (see below) |

Pins `[propext, Classical.choice, Quot.sound]` on `BoolB1eFits.buildLayoutFits` and `BuildLayoutBudB.pushC_eq` (in `BoolB1eFits`). No heartbeat raise. No ledger row: no no-abort contract was added.

## D1. The budget (`BuildLayoutBudB`)

- **What.** `blBud c = hB c + tB + outerB c + ckB + stB + plB`, in call order, read from the template's `Lcall`s (`Gen/Tmpl/Verifier/Layout/BuildLayout.lean`, 26 calls, `s0` to `s25`; corrected from 25 by review R1-3) and their argument registers:
  - `hB c = (8 c + 7) + ((3 c + 8) 8 + 7)`: `alloc(8 c)` at `0x134` (`x10 = x22`), `AllocB.allocBudget`; `Vec<usize>::reserve(c)` at `0x1bc` at capacity `c`, length `0`, `ReserveB.reserveBudget 8`.
  - `tB`: `tables` at `0x2e4` (batch 16).
  - `outerB c = Σ_{k<c} tabK k`, `tabK k = 3 rsvK k + pushC[k] + pullC[k] + countN[k] · cntCol`: per table, `extend_trusted` on `push` (`0x3c8`) and `pull` (`0x404`), each one `reserve` and one `Vec<Form>::clone` per coordinate vector (176's Link: `reserve`, `clone`, nothing else); `count_columns` (`0x410`, 0); `Vec<BusBlock>::reserve` on `count` (`0x424`); per count column `alloc(24)` (`0x450`, `x10 = 0x18`), `col` (`0x468`, `ColB.colBudget = 62`), `clone` of the one-`Form` vector (`0x484`, `vfCost [col 0 0] = 93`), its drop (0). `cntCol = 186`.
  - `rsvK k = (2 capB k + 56 + 56 + 8) 48 + 7`, `capB k = 64 · 2 ^ k`: `reserveBudget 48` bounded at table `k`. Each of the three `BusBlock` vectors is empty at the loop's entry, gets one `reserve` per table, and its length plus `additional` stays at most `51` (`push`, `pull`: `Σ push.len = 51`) or `45` (`count`), so at most `56`; `ReservePostB`'s `CapBound` (`cap' ≤ max(2 cap, len + additional, 8)`) keeps `cap ≤ 64 · 2 ^ k` before table `k`'s call by induction (`BuildLayoutBudB.capB_step`). Corrected by review R1-1: for `count` the step is `reserve`'s post at 45's own call; for `push` and `pull` the `reserve` is inside `extend_trusted`, and its no-abort post now carries the step (`ExtendTrustedBParts.PostKB`'s `CapStep`, batch 18 R1); before that fix 45 could not run this induction.
  - `ckB = 47 + 6 · ckCost 6`: `column_kappas` (`0x52c`) over the six tables (`ckBudget` at `x12 = 6`).
  - `stB = stBase 158 + 56 · 158 + 92`: `stack` (`0x548`) over the `nK = 158` kappas (`StackB.stBudget`).
  - `plB = 103 + 158 ((2 · 158 + 158 + 1 + 8) 24 + 7)`: `alloc(96)` at `0x5dc` (`x10 = 0x60`), then `do_reserve_and_handle` (`0x6a8`) only on a full vector (length = capacity), at most `nK` times (the shunt yields `nK` items), capacity at most `nK` there, `GrowAmortizedB.gaBudget` with `additional = 1`, size 24.
  - `keccak_shape`, both `next`s, the drops, `memcpy`, `count_columns` allocate nothing; `handle_error` and `panic_nounwind_fmt` are the abort paths to be refuted.
- **The Model link.** `pushC`, `pullC`, `countN` are literal lists; `pushC_eq`, `pullC_eq`, `countN_eq` prove them equal to `Model.tablesRust`'s per-table sums of `vfCost` (`24 len + 7 + Σ formCost`, `formCost f = 40 len + 7 + Σ (8 len + 7)`, exactly `FormSizeB.cloneFormsBudget`/`formBudget` read at a memory holding those Forms) and count-column counts, by `decide +kernel` (fast: only the lists' spines are reduced). `nK_eq`: `columnKappasRust tablesRust lm lb hs` has length 158 for all arguments.
- **Function of `x14`.** `blBudget regs m = blBud (min x14 6)`; the outer loop's bound is `min(6, heights, rows) = min(rows, 6)` (`Tables.lean`'s docstring), the heights' block `8 min(rows, 6)`. The rows loop reads `x14` words but allocates nothing.
- **The caller's bound `RowsB`: `6 ≤ x14`.** `keccak_shape` reads `table_log_heights[OP_KECCAK = 5]` (`KeccakShapeB` needs `6 ≤ a1`), so with fewer than six rows `build_layout` panics; `walk` passes `announced[1..1 + N_TABLES]` (`crates/verifier/src/lib.rs:290`), six rows. Under it `blBudget = blBud 6` (`blBudget_of_rows`). This is the conjunct `walk`'s no-abort proof owes besides `Fits`.
- **Below `2 ^ 30`.** `blFits : ∀ c, c ≤ 6 → blBud c < 2 ^ 30` by `decide +kernel` (closed after the bounded quantifier; no `omega` sees the sum). `blBud 6 = 59210530` (scratch `#eval`, not committed): `hB 6 = 270`, `outerB 6 = 1331858`, `ckB = 157469`, `stB = 620597`, `plB = 1832745`, `tB = 55267591`. With `heap_room`, `Fits blBudget` holds at `NEXT = heapStart`. It is part of `walk`'s (42) `Fits` at its call of 45.

## Finding: two callees of 45 have no no-abort contract

Batch 16's scoping says every callee of `build_layout` has one. Two do not (`notes/total-status.md`, "No-abort contracts": no row 168, no row 176; `grep -rn CloneForms Rv64mc/Proof --include=*B.lean` finds only uses of `CloneFormsT`'s lemmas):

- **168 `<Vec<Form> as Clone>::clone`**: only `CloneFormsT.SpecT` and `CloneFormsFreshT.SpecT`, both `AbortStop`. `build_layout` calls it directly at `0x484` (`OuterW.cl_sealed` uses `CloneFormsFreshT`). Its budget is already defined (`FormSizeB.cloneFormsBudget`, unused).
- **176 `Vec<BusBlock>::extend_trusted`**: only `ExtendTrustedT.SpecT`/`ExtendTrustedKeepT.SpecT`, `AbortStop`. `build_layout` calls it at `0x3c8` and `0x404` (`OuterA.et_sealed` uses `ExtendTrustedKeepT`). It calls `reserve` and 168.

Batch 16 listed "`clone` (`CloneB`)", but `CloneB` is `Vec<E>`'s and `Vec<usize>`'s clone (55, 165), not `Vec<Form>`'s.

A second dependency: `blBud`'s clone constants hold only for the tables' Model values, so the no-abort proof must know that `tables` returned `Model.tablesRust` (`TablesF.totalF`), not only `TablesBaseT.PostT` (what `TablesB.SpecB` gives). `TablesB`'s `SpecB` and `TablesF`'s functional contract have to be combined (`HoldsT.of_holds_post`-style) into a no-abort contract with the Model's values, and the Forms' sizes carried through the outer loop's frame (`OuterHeap`'s `KW3`, `Kb`) to each `extend_trusted` call, where `cloneFormsBudget` is read from memory.

## Evidence

From `formal/rv64mc`, `LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots`:

```
timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.BuildLayoutBudB Rv64mc.Table.BoolB1eFits > b3.log
-> rc=0, Build completed successfully (6544 jobs). BuildLayoutBudB 2.2 s, BoolB1eFits 2.2 s.
```

- No warning from the two modules. No `sorry`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, `maxHeartbeats` in them; no line over 120 characters (Python `len`); no U+2013 or U+2014.
- Axioms (scratch `#print axioms`): `pullC_eq`, `countN_eq`, `nK_eq`, `blFits` all `[propext, Classical.choice, Quot.sound]`; pinned in `BoolB1eFits` for `buildLayoutFits` and `pushC_eq`.
- Model values (scratch `#eval` of `Model.tablesRust`): widths `[13, 13, 7, 14, 14, 92]`, push lengths `[5, 5, 3, 5, 5, 28]`, the clone sums and count columns as `pushC`, `pullC`, `countN`.
- Docs: README `Proof/` bullet (after `TablesTailB`). No ledger row (no contract).

## Not done

- **Item 2, `build_layout` with no abort.** Not started, for the finding above: it needs, first, no-abort contracts for 168 (`Vec<Form>::clone`, beside `CloneFormsFreshT`, with `cloneFormsBudget`; about 700 lines of executor parts to copy with `NEXT` carried through two nested loops, as `SpecExtendFormB`'s `OInvB`/`IInvB`) and 176 (`extend_trusted`, beside `ExtendTrustedKeepT`, budget `reserveBudget 48 + Σ cloneFormsBudget`, about 850 lines), and a no-abort `tables` with the Model's values. Then the 13 `hstop` parts of `BuildLayoutT` (about 3500 lines). I recommend a batch for 168 and 176 before 45.
- No ledger note was added; the coordinator may want "45 owes `RowsB` and `Fits blBudget` at `walk`'s call" after the table once 45 is proved.

## Where to look hardest

1. `rsvK`'s capacity bound `capB k = 64 · 2 ^ k`: it relies on `ReservePostB`'s `CapBound` and one `reserve` per vector per table; `count`'s inner-loop stores do not reserve (they write into the room `reserve(count, n)` made).
2. `plB`: at most `nK` growths, each at capacity at most `nK`, only on a full vector (`Loop.lean`: `do_reserve_and_handle` when full).
3. `cntCol`'s clone: the vector `[col(local, 0)]` holds one `Form` of one term of one monomial; `vfCost [Form.col 0 0]` uses index `0`, but only lengths enter.

# Batch 18: `Vec<Form>::clone` (168) and `Vec<BusBlock>::extend_trusted` (176) with no abort

- Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-boolb-b1e17`.
- Base `257e25dc8`. Head `0db00c0d6`. Diff range `257e25dc8..0db00c0d6`.
- Commits: `28876b5e0` feat(formal): rv64mc Vec<Form>::clone (168) with no abort; `548a97442` feat(formal): rv64mc Vec<BusBlock>::extend_trusted (176) with no abort; `0db00c0d6` feat(formal): rv64mc tables (175) with no abort and the Model's values.

Paths are relative to `formal/rv64mc/`.

## Summary

| item | what | where |
| --- | --- | --- |
| 1 | 168 with no abort under `Fits cloneFormsBudget` (read at entry), post `CloneFormsFreshT.PostT` | `Proof/Layout/CloneFormsBParts`, `CloneFormsB`; `Table/BoolB1e18.cloneFormsB`, `cloneFormsW` |
| 1' | the budget at a memory holding Model `Form`s is `vfCost`; below `2^30` at every vector 45 clones | `Proof/Layout/CloneFormsBudB.budget_eq`; `Table/BoolB1eFits.cloneFormsFits`, `cloneColFits` |
| 2 | 176 with no abort under `Fits etBudget` (`reserveBudget 48` at the call plus each source's `cloneFormsBudget`) and `Captured`, post `ExtendTrustedBParts.PostKB` (`PostKT` and `reserve`'s capacity step) | `Proof/Layout/ExtendTrustedBParts`, `ExtendTrustedB`; `Table/BoolB1e18.extendTrustedB`, `extendTrustedW` |
| 2' | per-source charge and their sum are `vfCost` (`srcB_eq`, `srcsB_eq`); `etBudget < 2^30` at 45's calls given the capacity at most `capB k` (kept by `capStep_capB`) | `CloneFormsBudB.srcB_eq`, `srcsB_eq`, `capStep_capB`; `BoolB1eFits.extendTrustedFits`, `etBudget_lt`; `BuildLayoutBudB.capB_step` |
| 3 | `tables` with no abort and the Model's values, at every `e₀.lowerHeap h` | `Table/BoolB1e18.tablesBF` |

Ledger: two rows appended as the last rows of "No-abort contracts" (168, 176), and a note after the table (what 45 owes at its calls). README `Proof/` bullet and `Table/` list extended.

## D1. `<Vec<Form> as Clone>::clone` (168) with no abort

- **What.** `CloneFormsB.SpecB env p i need := HoldsT env p i need (PreB env) (CloneFormsFreshT.PostT env) SretVecOut` (no stop), `PreB := CloneFormsT.PreT ∧ Fits env cloneFormsBudget`. The proof re-runs `CloneFormsFreshT`: `exit` reused as is (its continuation has no stop); `join`, `back`, `after` restated in `CloneFormsBParts` (`joinB`, `backB`, `afterB`) with a bound `NEXT ≤ N` passed to their continuations (their stores never reach `NEXT`'s word: `join_mem`'s and `term_mem`'s `env.next` equations); `innerB`, `outerB`, `total` with `alloc` by `StateDerivedB.AllocW`, the monomial's clone by `CloneW` (`CloneB.within`'s form, `BoolB1a3.cloneUsizeW`), `handle_error` by `Aborts`, its three branches refuted.
- **The room.** `OInvB` carries `NEXT + (F n - F j) ≤ heapEnd`, `F = formsBudget m src` (read at entry `m`); `IInvB` carries `NEXT + (T len - T t) + rb ≤ heapEnd`, `T = termsBudget m (vecPtr m a)`, `rb = F n - F (j+1)`. Each step closes with variable-only lemmas (`mono_room`, `form_room`, `formsBudget_mono`, `termsBudget_mono`, `formsBudget_succ`, `termsBudget_succ`); no `omega` sees a closed budget. The clone reads its source below `NEXT` at entry, which the frame keeps (`getMem_below_next`), so the sizes the executor loads are the entry's (`hmb`, `hfb`).
- **Finding (proof-level, not a spec issue).** `CloneFormsT`'s invariants do not record `x22`, which holds the `isize::MAX / 40` word (`0x0333333333333333`) at the outer head and is spilled to `sp + 0x18` (`top - 152`) across the inner loop (template labels 36, 53, 89). With an abort allowed the T proof never needed it; the no-abort proof must refute the check `ltu x22 x26`. `OInvB` adds `R .x22 = 0x0333333333333333#64`, `IInvB` the slot `M.getMem (top - 152)`; `joinB`, `backB`, `afterB` take and pass them (`term_slot`: the term's seven stores avoid `top - 152`). The check then fails from `40 len < 2^63` (`FormT`'s buffer bound). The result's `24 n` check (`0x0555…`) and `alloc`'s null branches the executor refuted itself at the entry; in `outerB` the null branch is refuted by `AllocPost`'s `NEXT ≤ result`.
- **Claims.** No `sorry`/axiom; pins `[propext, Classical.choice, Quot.sound]` on `CloneFormsB.total`, `within`, `BoolB1e18.cloneFormsB`, `cloneFormsW`. `preB_lower`: `SretPre` as is, the slot's `InWin` lowered (`Placed`: below `NEXT` or on the stack, from `Owned`), `BufT` unchanged, `FormsT` lowered (`StateDerivedB.formsT_lower`, the elements below `NEXT` from `BufT`).
- **Satisfiable.** `CloneFormsBudB.budget_eq`: with `ElemsAt 24 (FormIn lo hi) m a1 fs` and `a2 = fs.length`, `cloneFormsBudget = vfCost fs` (batch 17's `vfCost`). `BoolB1eFits.cloneFormsFits : ∀ t ∈ Model.tablesRust, ∀ v ∈ t.flushes.push ++ t.flushes.pull, vfCost v < 2^30` and `cloneColFits : vfCost [Form.col 0 0] < 2^30`, by `decide +kernel`. With `heap_room`, `Fits` holds at `NEXT = heapStart`. It is part of `build_layout`'s (45) `Fits` at 0x484 (and through 176 at 0x3c8, 0x404).
- **Call sites, `Pre`.** `CloneFormsT.PreT` is what the T proofs already discharge at 45 (`OuterW.cl_sealed`) and 176 (`ExtendTrustedKeepT.loop`); `Fits`: at 176 from `etBudget` (`clone_budget`), at 45 0x484 owed by 45's no-abort proof (`vfCost [col 0 0]`). Other callers of 168 stay on their T contracts.
- **`Post` users.** 176's `loopB` uses `PostT` (the clone `VecFormT`, `FreshTermsT` for its footprint, as before) and the heap bound (to carry the room); 45 uses `PostT` at 0x484 as before.

## D2. `Vec<BusBlock>::extend_trusted` (176) with no abort

- **What.** `ExtendTrustedB.SpecB := HoldsT env p i need (PreB env) (PostKB env) OutT` (`PostKB := PostKT ∧ CapStep regs m (vecCap m' a0)`, added by review R1-1), `PreB := PreT ∧ Captured ∧ Fits env etBudget`, `etBudget = rsvE + srcsB m begin cnt`: `rsvE = (2 cap + len + cnt + 8) 48 + 7` (`reserveBudget 48` at the call, read through the prologue's stores) and `srcB m s = 24 len + 7 + formsBudget m ptr len` per source (`cloneFormsBudget` of its buffer and length). Proof: `ExtendTrustedKeepT`'s, `exit` reused, `body` restated (`bodyB`, `NEXT ≤ N` passed on; `blk_mem`'s `NEXT` equation), `loopB` and `total` with `reserve` by `ReserveSpecBW` and the clone by `CloneFormsW` (`BoolB1e18.cloneFormsW`).
- **The clone's charge is the entry's.** The clone reads its source after `reserve`, earlier clones and stores. `src_keep` (from `Args.srcM`'s argument) gives that the frame keeps the source's header and footprint (`InFoot`); `formsBudget_congr`: `formsBudget` reads only there (each `Form`'s header in the buffer, each monomial's length word in a terms' block); so `clone_budget`: the charge at the call is `srcB m src_j`.
- **`Captured`, new in `PreB`.** `within` lowers every window fact of `PreT`; the closure's three captures (`InWin` of `[a1+16]`, `[a1+24]`, `[a1+32] + 0x48`) could lie in the heap above `NEXT`, where they do not lower, so `PreB` asks them `Placed`. At 45 (`sites2.py extendTrustedMapIterVecFH61757d77`: `BuildLayout` 241, 256; the iterator at `sp + 0xd8`) they are `sp + 0x1a0` and `sp + 0x148` (stores at template steps before the call, on the stack) and `table + 0x48` (`x22`, a `Table` in `tables`' buffer, below `NEXT`).
- **Executor cost.** Sealing was needed: with `Fits etBudget` and `Captured` open, the entry's `rv_autoT` timed out at 1,000,000 heartbeats (`whnf` of `srcsB`); `FitsS`, `CapS` (`@[irreducible]`) and `preBS_eq` fix it, as `SpecExtendFormB.FitsS`. Then `omega` timed out on goals whose context held `reserve`'s capacity bound over the prologue's `setMem` chain; it is cleared after use, `srcsB` generalized with its equation kept as `True → …`, and the two budget steps closed by `fits_pre`, `fits_post`.
- **Heartbeats.** `ExtendTrustedB.total`: `set_option maxHeartbeats 700000` with a reason comment. Measured: a scratch copy with `#count_heartbeats in` printed `Used 464632 heartbeats` (1.5x is about 697000). `ExtendTrustedKeepT.total` already needed 400000.
- **Satisfiable.** `CloneFormsBudB.srcB_eq` (with `FormIn` elements, `srcB = vfCost`); `BoolB1eFits.extendTrustedFits : ∀ k < 6, rsvK k + pushC[k] < 2^30 ∧ rsvK k + pullC[k] < 2^30` (`decide +kernel`; its axioms `[propext]`). Corrected by review R1-1, R1-2: `BoolB1eFits.etBudget_lt` proves `etBudget regs m < 2^30` from `k < 6`, `vecCap ≤ capB k`, `len + cnt ≤ 56` and `srcsB = pushC[k]` or `pullC[k]`; `CloneFormsBudB.srcsB_eq` gives the last from the sources' `FormIn` values, `capStep_capB` (over `BuildLayoutBudB.capB_step`) the capacity table by table from `PostKB`'s `CapStep`. What 45 supplies: the sources' `FormIn` values (from `tablesBF`) and the lengths (51, 45 at most). It is part of 45's `Fits`.
- **`Post` users.** 45 at 0x3c8, 0x404 uses `PostKT` (`OuterA.et_sealed` over `ExtendTrustedKeepT`), and will take the heap bound from `extendTrustedW` and the capacity step (`CapStep`) for its `capB` induction.

## D3. `tables` with the Model's values

- `BoolB1e18.tablesBF`: at every `e₀.lowerHeap h` (with `hend` at `e₀`), `BoolB1e16.tablesW`'s post (`PostT`, `NEXT ≤ NEXT₀ + tB`) and `TablesT.PostF e₀` (each `Table` `Model.tablesRust`'s) by `HoldsT.of_holds_lower` over `LayoutP8P5m.tablesF`'s `holds_abort`; `hlo` at the lower end from `e₀.layout` and `hend`, `Windows` raised by `Windows.raise`. This is the combination the plan for 45 asked for (item 3).

## Evidence

From `formal/rv64mc`, `LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots`:

```
timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.CloneFormsBParts \
  Rv64mc.Proof.Layout.CloneFormsB Rv64mc.Proof.Layout.CloneFormsBudB Rv64mc.Proof.Layout.ExtendTrustedBParts \
  Rv64mc.Proof.Layout.ExtendTrustedB Rv64mc.Table.BoolB1e18 Rv64mc.Table.BoolB1eFits > b18_4.log
-> rc=0, Build completed successfully (6730 jobs); no warning from these modules.
   CloneFormsBParts 14 s, CloneFormsB 16 s, CloneFormsBudB 1.8 s, ExtendTrustedBParts 9.2 s, ExtendTrustedB 21 s,
   BoolB1e18 1.9 s, BoolB1eFits 2.8 s.
```

- No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by` in the new modules; one `maxHeartbeats` (D2). No line over 120 characters (Python `len`), no U+2013 or U+2014.
- Axiom pins (`#guard_msgs`): `CloneFormsB.total`, `within`; `CloneFormsBudB.budget_eq`; `ExtendTrustedB.total`, `within`; `BoolB1e18.cloneFormsB`, `cloneFormsW`, `extendTrustedB`, `extendTrustedW`, `tablesBF`; `BoolB1eFits.cloneFormsFits`, `cloneColFits` (all `[propext, Classical.choice, Quot.sound]`), `extendTrustedFits` (`[propext]`).
- No existing statement changed. Existing files edited: `Table/BoolB1eFits` (three theorems appended, docstring), `README.md`, `notes/total-status.md`.

## Not done

- `build_layout` (45) with no abort: not started (its 13 `hstop` parts). Its callees now all have no-abort contracts: `tables` with the Model's values (`tablesBF`), 168 (`cloneFormsW`), 176 (`extendTrustedW`).
- At 45's calls, `Captured` and the hypotheses of `etBudget_lt` (the induction on `capB` over the three vectors, the sources' `FormIn` values) are owed by 45's proof; the lemmas they use are proved (R1 section).
- Callers of 168 other than 45 and 176 keep their T contracts.

## Where to look hardest

1. The `x22`/slot tracking (D1): `OInvB`'s `R .x22`, `IInvB`'s `top - 152` slot, `term_slot`, and `outerB`'s frame store of `x22` into `top - 152` before the inner loop.
2. `clone_budget` and `formsBudget_congr`: the clone's charge equals the entry's only because the frame keeps the source's footprint; `src_keep` repeats `Args.srcM`'s case split.
3. `Captured` (D2): a new precondition conjunct; check the three captures at `BuildLayout` 241 and 256.
4. `cloneFormsFits`/`extendTrustedFits` bound Model numbers; the link from memory to Model values at 45 (`FormIn` of the push/pull vectors) is 45's to supply.

## Batch 18, review R1 fixes

- Commit: one more, on top of `0db00c0d6` (head given in the final message). Diff range `257e25dc8..<head>`.
- **R1-1.** `ExtendTrustedBParts.CapStep regs m c := c ≤ 2 cap ∨ c ≤ len + cnt ∨ c ≤ 8` (the entry's header, `@[irreducible]`: unsealed it made the executor's closers time out), `PostKB := PostKT ∧ CapStep regs m (vecCap m' a0)`; `SpecB` strengthened in place (new, unmerged contract). `ExtendTrustedB.total` derives `CapStep regs m C1` for the buffer `reserve` leaves (`C1 = m1.getMem a0`) from `ReservePostB`'s bound (`hret1_25`, read through the prologue's stores and `cnt_toNat`); `loopB` and `bodyB` take it as a hypothesis (`C1` is fixed: the loop never writes the capacity word) and pass it to `exitB`, `ExtendTrustedKeepT.exit` restated with one more post conjunct (the final length store leaves the capacity word `C1`). `BuildLayoutBudB.capB_step` (pure `Nat`) and `CloneFormsBudB.capStep_capB` (at `CapStep`): from `cap ≤ capB k` and `len + cnt ≤ 56`, the capacity at return is at most `capB (k + 1)`. `BuildLayoutBudB`'s docstring and the ledger note now say where the step comes from for each vector.
- **R1-2.** `CloneFormsBudB.srcsB_eq` (sources `i < vs.length` each `ElemsAt 24 (FormIn lo hi)` with their lengths: `srcsB = Σ vfCost`); `BoolB1eFits.etBudget_lt` (above). Its arithmetic is a `Nat` lemma `et_le` over a bound variable, proved with `Nat` monotonicity lemmas: `omega` timed out (200000 heartbeats, `isDefEq`) on it in `BoolB1eFits`' context, even over a variable bound. Axioms `[propext]`.
- **R1-3.** 26 calls (D1 corrected).
- **R1-4.** README: "the budget and `Captured` sealed".
- **R1-5.** Row 175 lists `BoolB1e18.tablesBF`.
- **Heartbeats.** `ExtendTrustedB.total` re-measured after R1-1: `#count_heartbeats` `Used 465154 heartbeats`; the limit 700000 stays (1.5x).
- **Evidence.** `timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.BuildLayoutBudB Rv64mc.Proof.Layout.CloneFormsBParts Rv64mc.Proof.Layout.CloneFormsB Rv64mc.Proof.Layout.CloneFormsBudB Rv64mc.Proof.Layout.ExtendTrustedBParts Rv64mc.Proof.Layout.ExtendTrustedB Rv64mc.Table.BoolB1e18 Rv64mc.Table.BoolB1eFits` -> rc=0, `Build completed successfully (6730 jobs)`, no warning from these modules; pins unchanged except `etBudget_lt` `[propext]`.

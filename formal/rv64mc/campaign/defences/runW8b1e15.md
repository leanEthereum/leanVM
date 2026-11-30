# Defence: wave 8, track B1e (MainSpecB: layout), batch 15

- Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-boolb-b1e15`.
- Base `73121650c`. Head `2e1031bae`.
- Commit: `2e1031bae` feat(formal): rv64mc's memset and keccak_f keep NEXT

Paths are relative to `formal/rv64mc/`.

## Summary

| # | function | what | where |
| --- | --- | --- | --- |
| 229 | `memset` | `MemsetSafeT` with no stop and `NEXT` kept (budget 0), under `MemsetPreBP` | `Proof/Runtime/MemsetKeccakB` (`memsetP`, `memsetP_lower`); `Table/BoolB1e15.memsetW` |
| 114 | `keccak_f` | `KeccakFSafeT` with no stop and `NEXT` kept (budget 0), under `KeccakPreBP` | `Proof/Runtime/MemsetKeccakB` (`keccakP`, `keccakP_lower`); `Table/BoolB1e15.keccakFW` |
| 175 | `tables` | not done (see below) | |
| 45 | `build_layout` | not started | |

Pins `[propext, Classical.choice, Quot.sound]` on `BoolB1e15.memsetW` and `keccakFW`.

## D1. The leaves: `HoldsT.within` with budget 0, the destination `Placed`

- **What.** `MemsetPreBP := MemsetPreT ∧ (n = 0 ∨ Placed env m dst n)` and `KeccakPreBP := KeccakPreT ∧ Placed env m state 200`. `memsetP` and `keccakP` are the total contracts with the precondition strengthened (`Isa.TContract.mono`, as `MemcmpB.totalP`). `memsetP_lower` and `keccakP_lower` give the precondition at `env.lowerHeap hE` for `NEXT ≤ hE` through `WinB.InWin.lower`. `KeccakPreT` writes the window out by hand, but it is `InWin` by definition, so `hw'` is a plain type ascription. Then `HoldsT.within (B := fun _ _ => 0)` gives the `…W` theorems, as `BoolB1c3.memcmpW` and `BoolB1e5.cellLanesW`.
- **Why `Placed` and not `MemcpyNextB`'s route.** `memcpy` keeps `NEXT` because `CopyPostT` has a byte frame. `MemsetPostT` (only `r' .x10 = regs .x10`) and `KeccakFSafeT`'s post (`True`) have no byte frame. `Env.Frame` lists `a = env.nextAddr` among the words a call may write, so `NEXT` cannot be read off the frame either. So `within` is the only route, and it needs `InWin` at the lowered heap end, hence `Placed`.
- **Pre conjuncts at the sites.** At `tables` (175), `memset` (site 25) and `keccak_f` (site 28) both receive `sp + 0x50`, a frame address above `stackLimit`, so `Placed.of_stack` discharges `Placed`. The other conjuncts are the total contracts' own, already discharged in `TablesT.total`.
- **Post users.** `tables`' no-abort proof (175, not done) needs the `NEXT` bound across these two calls, to discharge the later builders' `Fits`.
- **Budget.** 0, so there is nothing to bound below `2 ^ 30`. Not part of any `Fits`.

## Evidence

From `formal/rv64mc`, `LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots`:

```
timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Runtime.MemsetKeccakB Rv64mc.Table.BoolB1e15 > b1.log
-> rc=0, Build completed successfully (5036 jobs).
```

- No warning from the new modules, and no `sorry`, `axiom`, `native_decide`, `bv_decide`, `implemented_by` or `maxHeartbeats` in them. No line is over 120 characters (Python `len`). No U+2013 or U+2014.
- Docs: in the README, the `Proof/` bullet (after `MemcpyNextB`) and the `Table/` list (`BoolB1e15`). In `notes/total-status.md`, two rows (229 and 114, `NEXT` kept) are the last rows of "No-abort contracts", before the notes.

## Not done

- **175 `tables`.** I wrote and built a budget-and-restatement module, `TablesBudB`, but did not commit it. A copy is at `.../scratchpad/runW8b1e15/TablesBudB.lean.wip`, and it built with rc=0. It contains:
  - `tBud XK X0 X1 XS XD XJ`, the callees' budgets in call order (`from_elem` at 92/13/13/7/14/14, `alloc(480)` `487`);
  - `tB`, the closed instance;
  - sealed `FitsK`, `FitsA` (`flushes_arith`'s opcode), `KPostK`, `EPostB`, `BPostK`;
  - the restating lemmas `kC`, `feB`, `arB`, `bldB` from the `…W` Table shapes.

  Pitfall met: `subst hX` with a closed budget (`kTC bcK`) hits maximum recursion. The fix is to keep the budget a variable and `rw [← hX]`.

  What remains is a set of executor copies. The T parts (`TablesT.total`'s entry run, `Loop.loop`, `Rounds.p55`..`p145`, `Tail.p165`/`p184`) all take `hstop : AbortStop → Q`, which a no-stop goal cannot supply, so each must be copied, not reused:
  - each with B callees and the bound `NEXT ≤ NEXT₀ + prefix` in its continuation;
  - the sliceIndexFail branch (label 31, `vecLen = 92 < 40` false) and the alloc-null branch made infeasible;
  - a lemma `next_chain6` (the six stack stores of a round's copy keep `NEXT`).

  After those: `preB_lower`, `within`, the Table theorems, and `tB < 2 ^ 30` in `BoolB1eFits`. Stopped here at the end of my working budget for this run.
- **45 `build_layout`.** Not started. It waits on 175.

## Where to look hardest

1. `MemsetKeccakB.memsetP_lower`: the `n = 0` cases of the window and of `Placed` are handled separately.
2. `BoolB1e15.keccakFW` at `env.lowerHeap hE` reuses `hd : KeccakTables env`. This typechecks because `lowerHeap` changes only `heapEnd`, and `InData` reads `env.data`.

# Batch 16: `tables` (175) with no abort

- Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-boolb-b1e15`.
- Base `2e1031bae`. Head `1c3ed68d4`.
- Commit: `1c3ed68d4` feat(formal): rv64mc tables (175) with no abort

## Summary

| # | function | what | where |
| --- | --- | --- | --- |
| 175 | `tables` | `TablesBaseT.PostT` with no stop, under `Fits` of the constant `tB`; heap use `tB` | `Proof/Layout/TablesB` (`totalBX`, `totalB`, `preB_lower`, `within`), parts `TablesBudB`, `TablesLoopB`, `TablesRoundsB`, `TablesTailB`; `Table/BoolB1e16.tablesB`, `tablesW`; `BoolB1eFits.tablesFits` |
| 45 | `build_layout` | not started (scoping below) | |

Pins `[propext, Classical.choice, Quot.sound]` on `TablesB.totalB`, `TablesB.within`, `BoolB1e16.tablesB`, `tablesW`, `BoolB1eFits.tablesFits`. No heartbeat raise.

## D1. The budget and the restated callees (`TablesBudB`)

- **What.** The previous batch's `TablesBudB` unchanged: `tBud XK X0 X1 XS XD XJ = XK + 6048 + (487 + X0 + 992) + (X1 + 992) + (XS + 608) + (XD + 1056) + (XJ + 1056)`, the callees in call order (`flushes_keccak`; `from_elem` at `92`; `alloc(480)`, `flushes_arith` opcode `0`, `from_elem` at `13`; `flushes_arith` opcode `1`, `from_elem` at `13`; `flushes_set`, `from_elem` at `7`; `flushes_deref`, `from_elem` at `14`; `flushes_jump`, `from_elem` at `14`). `tB` closes it at `kTC bcK`, `arT (bcA 0#64)`, `arT (bcA 1#64)`, `setB bcR mcR`, `DT (dJ cD sD)`, `JT (jJ …)`. Each builder makes its own `Flushes`, so no `pair` term enters and nothing compounds: the sum is additive.
- **Why sealed.** `FitsK`, `FitsA`, `KPostK`, `EPostB`, `BPostK` are irreducible, so the executor leaves each callee's `Fits` as one goal and keeps each post as one hypothesis, and the T lemmas (`round_ok`, `h29_of`) take the post's first half unchanged.

## D2. The parts, with `NEXT` carried

- **What.** `TablesT`'s executor parts take `hstop : AbortStop → Q`, which a no-stop goal cannot supply, so they are copied:
  - `TablesTailB.p165B`, `p184B`: `TablesT.p165`/`p184` verbatim but for `hstop` and `memcpy`'s stop (generated by a script from `TablesT/Tail.lean`). Nothing there allocates, so no bound is carried.
  - `TablesLoopB.loopB`: `TablesT.loop` with `NEXT ≤ K` in the invariant and in the continuation; the two stores of a pass keep `NEXT` (the existing `e1`, `e2`).
  - `TablesRoundsB.p55B` .. `p145B`: each takes `NEXT ≤ NEXT₀ + A` at its entry, `NEXT₀ + T ≤ heapEnd` and `A + c ≤ T` (`c` its callees' budgets), discharges each callee's `Fits` by `fitR`, and passes `NEXT ≤ NEXT₀ + (A + c)` on. The round's copy keeps `NEXT` (`next_chain6`, its six stores at or above `stackLimit`), applied by `Eq.trans_le` so that the unifier reads `chain6`'s addresses off the goal.
  - `TablesB.totalBX`: `TablesT.total`'s entry run at variable budgets. `NEXT` after the prologue is `NEXT₀` (`ent_ok`), then `bndH` adds `flushes_keccak`'s `XK` and `from_elem`'s `64 · 92 + 160`; `memset`, `keccak_f` and `memcpy` add `0`, and the two stores before the loop keep it (`e6`).
- **The two aborts.**
  - `slice_index_fail` (label 31): reached when `vecLen < 40`; `h29_of`'s `vecLen m2 (top - 64) = 92` gives `e48`, and `92#64 < 40#64` is refuted by `decide`.
  - `alloc`'s null branch to the panic (`p55B`): `AllocPost` gives `NEXT ≤ r1 .x10 = 0`, against `Windows.next_ge`.
- **Pitfall met (new).** `omega` hits maximum recursion depth on `A + (487 + X0 + 992) ≤ T ⊢ A + 487 ≤ T`, even with an empty context (reproduced in a scratch file; `A + (X0 + 992) ≤ T ⊢ A ≤ T` passes). Any `omega` whose context holds such a fact fails too. So the parts wrap the prefix facts as `True → …` and close every budget step by lemmas over variables only (`bnd1`, `bnd2`, `bnd3`, `fitR`, `p2a` .. `p3c`, `le1` .. `le6`, `bndH`, `bndK`, `fitK0`). Constants such as `64 * 13 + 160` meet `992` only by defeq in `exact`.
- **Closing.** `totalB` instantiates `totalBX` through `kC hfk rfl`, `feB`, `arB hfa rfl` (twice, opcodes `0` and `1`), `bldB` (set, deref, jump, `PostF → PostT` by `.1`), `keepsNext` for `memcpy`; no closed sum is compared, `PreBX env (tBud …)` is `PreB env` by delta of `tB`.

## Pre conjuncts at the site and post users

- `python3 campaign/scripts/sites2.py tables`: one site, `BuildLayout` 184, `x10 = sp + 0x40`, a frame object. `PreB = PreT ∧ Fits tB`: `PreT` as in `TablesBaseT.SpecT` (discharged by `BuildLayoutT.tb_ok` today); `Fits tB` is owed by `build_layout`'s no-abort proof, from its own budget (45, not started).
- Post users: `build_layout`'s no-abort proof needs `PostT` (as `tb_ok` reads it) and the heap bound `+ tB` from `tablesW`, to discharge its later callees' `Fits`.

## Budget below the heap

`BoolB1eFits.tablesFits : tB < 2 ^ 30` by `decide +kernel` (value `55267591` by `#eval` in a scratch file, not committed); with `heap_room`, `PreB`'s `Fits` holds at `NEXT = heapStart`. It will be part of `build_layout`'s `Fits` at its call of 175.

## Evidence

From `formal/rv64mc`, `LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots`:

```
timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.TablesBudB Rv64mc.Proof.Layout.TablesLoopB Rv64mc.Proof.Layout.TablesRoundsB Rv64mc.Proof.Layout.TablesTailB Rv64mc.Proof.Layout.TablesB Rv64mc.Table.BoolB1e16 Rv64mc.Table.BoolB1eFits > b3.log
-> rc=0, Build completed successfully (6558 jobs).
```

- Times: `TablesTailB` 12 s, `TablesRoundsB` about 10 s, `TablesB` 7.5 s, the others under 3 s. `lean-check.sh` peaked at 5.7 GB.
- No warning from the new modules (the only ones are the existing module-system notes in `Proof/Field/Reverse.lean`). No `sorry`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, `maxHeartbeats` in them; no line over 120 characters (Python `len`); no U+2013 or U+2014.
- Docs: README `Proof/` bullet (after `FlushesKeccakC`) and `Table/` list (`BoolB1e16`); `notes/total-status.md` row 175 as the last row of "No-abort contracts".

## Not done

- **45 `build_layout`.** Not started; I stopped after 175. What I found while scoping:
  - Every callee has a no-abort contract: `alloc` (`AllocW`), `vec_usize`'s and `vec_bus_block`'s `reserve` (`ReserveB`), `do_reserve_and_handle` (`DoReserveB`), `clone` (`CloneB`), `col` (`BytecodeB.ColAB`), `count_columns`, `keccak_shape`, `column_kappas`, `stack`, `next` (`BoolB1e`, `ColumnKappasB`, `StackB`, `PlacementNextB`), `tables` (this batch); the drops and `memcpy` have no stop already.
  - Thirteen of `BuildLayoutT`'s 25 files take `hstop` or `AbortStop` (`Heights`, `Loop`, `LoopHead`, `LoopStore`, `Mid`, `OuterA`, `OuterC`, `OuterE`, `OuterL`, `OuterW`, `Place`, `Tables`, `Total`, and `OuterStmt`'s statement `OuterTn`), about 3500 lines to copy with `NEXT` carried; `OuterTn` needs a B statement beside it.
  - The budget is not a constant: the rows and heights loops allocate in `x14` (the rows' count, `8 x14` bounded by `PreT`'s `InWin`), the outer loop per table's count columns, `column_kappas`' `47 + t (3680 t + 4157)` at `t = 6`, `stack`'s and `next`'s at the placements' count. Both loops' invariants need a bound linear in the passes done (as `ColumnKappasB`'s `XB`), and the `2 ^ 30` bound needs `x14` bounded by the caller.
  - Lesson for it: keep budget constants out of `omega`'s context (D2's pitfall).

## Where to look hardest

1. `TablesB.totalBX`'s refutation of `slice_index_fail`: `hc : m2.getMem (top - 48) < 40#64` and `e48` from `h29_of`'s `l2`.
2. `TablesRoundsB.next_chain6` and its use through `Eq.trans_le`: the addresses are those of the executor's stores (`A0 = top + tw k + 24`).
3. `TablesB.totalB`'s `bldB (PreT := …)` for `flushes_jump` (its `PreT` is `FlushesSetT.PreT` by defeq, as in `TablesT.total`).
4. `BoolB1e16.tablesW` at `env.lowerHeap hE` reuses `hlo` and the `InData` facts: `lowerHeap` changes only `heapEnd`.

## Coordinator note (review R1 of batches 15 and 16)

Clean. `Placed` is discharged by the executor's closer, not `Placed.of_stack` (never called). `TablesB`'s docstring corrected at merge (`verifier::`, one entry abort plus `alloc`'s null in `p55B`); the owed-at-callers note added after the table.

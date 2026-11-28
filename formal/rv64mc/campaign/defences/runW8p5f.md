# Defence: wave 8, track P5 (layout), batch 6

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p5f`. Base `3ffbbc845`. Head `a7e37fb50`. Commits:

* `743e9f776` refactor(formal): rv64mc HoldsT.exists_ghost and and_post move to Core/HoldsTComb (item 1)
* `a7e37fb50` feat(formal): rv64mc state_derived (194) and state_step (205) return Model.FlushesRust's, at the image

Paths below are relative to `formal/rv64mc/`.

## Summary

| idx | function | proof | `Table` (all in `Table/LayoutP8P5f`) | hypotheses |
| --- | --- | --- | --- | --- |
| (shared) | `HoldsT.exists_ghost`, `and_both`, `and_post` | `Core/HoldsTComb` | - | - |
| 194 | `Flushes::state_derived` | `Proof/Layout/StateDerivedF.totalF` | `stateDerivedF`, `stateDerivedW` | env, clmul table |
| 205 | `Flushes::state_step` | `Proof/Layout/StateStepF.totalF` | `stateStepF`, `stateStepW` | env, clmul table |

Item 1 is done. Item 2: 194 and 205 done; 198, 197, 210, 196, 195 not done (one shared obstacle, see "Not done").

## Claims common to the batch

* Files: `git diff 3ffbbc845 --name-status` lists `A` for `Core/HoldsTComb.lean`, `Proof/Layout/StateDerivedF.lean`, `Proof/Layout/StateStepF.lean`, `Table/LayoutP8P5f.lean`; `M` for `Proof/Layout/FormAddG.lean` and `Proof/Layout/LayoutLimbF.lean` (item 1: the two combinators removed, the new module imported, one named argument renamed `i` to `f`), `README.md` (Core bullet, `Proof/` bullet, `Table/` list) and `notes/status.md` (rows 194, 205). No existing `Core/` file, statement, spec or other proof changed.
* No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, `maxHeartbeats` in the new or changed files (grep: empty, apart from the `#print axioms` lines). No line over 120 characters (Python `len`), no en- or em-dashes.
* Every `Table` theorem (4) pins `[propext, Classical.choice, Quot.sound]` by `#guard_msgs in #print axioms`; so do `StateDerivedF.totalF` and `StateStepF.totalF`.
* Evidence (after the last edit, from `formal/rv64mc`):
  * `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Core.HoldsTComb Rv64mc.Table.LayoutP8P5d Rv64mc.Table.LayoutP8P5e` (after item 1, rebuilding `FormAddG`, `LayoutLimbF` and their dependents) -> `Build completed successfully (5546 jobs).`, exit 0.
  * `campaign/scripts/lean-slot.sh --timeout 2300 lake build Rv64mc.Proof.Layout.StateDerivedF Rv64mc.Proof.Layout.StateStepF Rv64mc.Table.LayoutP8P5f` -> `Build completed successfully (5550 jobs).`, exit 0; the only warnings are the pre-existing `Proof/Field/Reverse.lean` module-system notes.
  * `lean-check.sh` per file: `HoldsTComb` 2.3 s, `FormAddG` 2.4 s, `LayoutLimbF` 10.9 s, `StateDerivedF` 9.8 s, `StateStepF` 4.1 s, `Table/LayoutP8P5f` 2.2 s; peaks at most 4.3 GB.

## D1. Item 1: `Core/HoldsTComb`

* **What.** `HoldsT.exists_ghost` (verbatim from `FormAddG`, its implicit `i` renamed `f` as in the other `Core/` files) and `HoldsT.and_post` (from `LayoutLimbF`) in a new `Core/` module, with their common form `HoldsT.and_both`: two contracts of one function, the second stopping only at `AbortStop`, give one under `Pre ∧ Pre'` with `Post ∧ Post'`, the first's frame and stop. `and_post` is `and_both` under `Pre ∧ Pre` (`.mono`).
* **Why `and_both`.** `state_derived` needs `pair`'s `Form` contract (`PairFormT.SpecT`, pre `PairFormT.PreT`) and its functional one (`PairW.SpecF`, pre `PairT.PreT ∧ …`) together; their preconditions differ, so `and_post` does not apply directly.
* **Callers.** `FormAddG.specG_of` (`exists_ghost`, named argument `(f := i)`), `LayoutLimbF.colAF_of`, `prodAF_of` (`h.and_post h'`). No other file named them (`grep -rn "exists_ghost\|and_post" Rv64mc`), so no aliases were kept.

## D2. 194 `Flushes::state_derived` (`StateDerivedF`)

* **Contract.** `SpecF env p i need := ∀ fl fn fp, HoldsT … (PreF env fl fn fp) (PostF env fl fn fp) OutT AbortStop`.
  * `PreF := StateDerivedT.PreT ∧ PairW.FlushesIn env m a0 fl ∧ ArgsIn env fn fp regs m`.
  * `ArgsIn := ∃ lo, lo ≤ NEXT ∧ FormIn lo NEXT m a1 fn ∧ FormIn lo NEXT m a2 fp ∧ Below m a0 lo ∧ Below m (a0 + 24) lo`, `Below m v lo := cap = 0 ∨ ptr + 24 cap ≤ lo` (both of `self`'s buffers end at or below `lo`).
  * `PostF := StateDerivedT.PostT ∧ FlushesIn env m' a0 (Model.FlushesRust.stateDerived fl 0 1 fn fp)`.
* **Why `0 1`.** The template hard-codes `col(0, 0)` and `col(1, 0)` (instructions 44 to 52: `x11 = 0, x12 = 0`, then `x11 = 1, x12 = 0`), and `constant(1)` twice (14, 39). `stateDerived fl 0 1 fn fp = pair fl [constantRust 1, fn, fp] [constantRust 1, colRust 0 0, colRust 1 0]` by unfolding; the final `exact` closes it by `rfl`.
* **Why `ArgsIn` and `lo` existential.** `PairW.HeldIn` of the pushed vector needs one region holding its block and every `Form`'s terms, apart from both of `self`'s buffers. The block is allocated in the call (above `NEXT` at entry); `npc`'s and `nfp`'s terms come from the caller. With their region `[lo, NEXT)` above the buffers (`Below`, row 194's owed condition stated in Lean), the push region is `[lo, NEXT at pair)`. `lo` is existential so callers name the contract with its value ghosts only; `hi` is `NEXT` itself (state-determined), so `rv_autoT … using` sees no metavariable at a call.
* **Proof.** `StateDerivedT`'s three segments again (`totalF` to instruction 68, `midF` to 106, `finF` to the return), the same executor calls (`rv_autoT hp stop [68]`, `rv_symT hp stop [106]`, `rv_symT hp`), reusing `blk1_of`, `blk2_of`, `pair_pre`, `fin_post`. The values ride as extra hypotheses, sealed as `True → _` before each executor run (the pitfall in `notes/total-correctness.md`):
  * `blk1F` (at 34): `PushV m C a0 (top - 112) [constantRust 1, fn, fp] (NEXT C)`, `PushV` being `HeldIn` with `hi` bounded by a number and `BufOff` read at the entry `m`. `constant`'s `FormIn [NEXT m1, NEXT m3)` kept by `chain1` and widened; `npc`, `nfp` moved to `b + 24`, `b + 48` by `formIn_move` (their headers are caller's frame objects, so `m3` agrees with `m` there; their region lies below `NEXT m`); the header `(3, b, 3)` from `chain1_get` (`coords3`).
  * `blk2F` (at 53): the pushed vector kept, now with `hi ≤ b` (the second block); `constant(1)`'s `Form` in `b` and the two `col`s' at `top - 88`, `top - 64`, each `FormIn [b + 72, NEXT)`.
  * `pairF_pre` (at the call, memory `chain2 M b top`): `FlushesIn` of `self` kept from the entry (`flushesIn_keep`: below `NEXT m` and `self`'s 48 bytes kept; element headers below `NEXT` by `FromElemVecFormT.buf_word`); the pushed vector `HeldIn` (`chain2` writes only `[b + 24, b + 72)` and `[top - 64, top - 40)`); the pulled vector `HeldIn` in `[b, NEXT)`: the three `Form`s moved into the block (region `[b + 72, NEXT)` kept, so widened to `[b, NEXT)` after the move), the buffers below `NEXT m ≤ b` (`bufOff_of_vecT`).
  * `pair` is taken as `pairF_of`: `PairFormT.SpecT` and `PairW.SpecF fl ps qs` combined by `and_both`, sealed (`PPreF`, `PPostF`); `ps`, `qs` are the concrete lists, so no metavariable.
* **Sites** (`python3 campaign/scripts/sites2.py stateDerived`): `StateStep 18` (`a1 = sp`, `a2 = sp + 0x18`), `FlushesJump 74` (`a1 = sp + 0x38`, `a2 = sp + 0x68`, `self = sp + 8`).
  * `PreT`: as today (both callers already discharge `StateDerivedT.PreT`: `StateStepT.sd_pre` in Lean, `flushes_jump` class D).
  * `FlushesIn`: the caller's Model value of `self` (state_step: its own `PreF`; flushes_jump: `Flushes::default()`, both vectors empty, `FlushesIn` of `⟨[], []⟩` is lengths `0`).
  * `ArgsIn`: state_step, discharged in Lean (`StateStepF.sdF_pre`, `lo = NEXT at its entry`). flushes_jump: `self` is `Flushes::default()` (`layout.rs:281`), capacity `0` for both, so `Below` by its first disjunct; the two `Form`s are `prod + prod + col` built just before (`layout.rs:282-287`), `FormIn [NEXT before the first builder, NEXT at the call)` by the builders' and `add`'s `SelfV`s widened (`formIn_lo`, `formIn_mono`). Argued, not discharged (caller class D).
* **Post users**: `state_step` (below), `flushes_jump` (its `Flushes` value, then `bytecode`, `memory_cols`), mirrored by `Model.flushesJumpRust`-style values over `FlushesRust.stateDerived`.

## D3. 205 `Flushes::state_step` (`StateStepF`)

* **Contract.** `PreF fl := StateStepT.PreT ∧ FlushesIn env m a0 fl`; `PostF fl := StateDerivedT.PostT ∧ FlushesIn env m' a0 (Model.FlushesRust.stateStep fl 0 1)`.
* **Why `0 1`.** The template builds `col(0, 1)` (instructions 41, 43: `x12 = 1`, `x11 = 0`) and `col(1, 0)` (51, 53); `stateStep fl 0 1 = stateDerived fl 0 1 (colRust 0 1) (colRust 1 0)` by unfolding, and `state_derived`'s contract is instantiated at those two values (`hsd fl _ _` with `SPreF`, `SPostF`).
* **Proof.** `StateStepT.total`'s run, `state_derived` through `SPreF`/`SPostF` (sealed). The call's goal is `⟨sd_pre …, sdF_pre …⟩`: `sdF_pre` gives `FlushesIn` kept (`flushesIn_keep`) and `ArgsIn` with `lo = NEXT at entry`: the first `col`'s `FormIn [NEXT m, NEXT M1)` kept by the second `col` (header at `top - 64`, outside its slot `[top - 40, top - 16)`) and widened; the second's `FormIn [NEXT M1, NEXT M2)` widened down; `Below` from `self`'s buffers being `Live` at the entry (`below_of_vecT`). The return as before, `FlushesIn` from `SPostF` (`sPostF_flushes … rfl`).
* **Sites** (`sites2.py stateStep`): `FlushesArith 18`, `FlushesDeref 98`, `FlushesKeccak 24`, `FlushesSet 14`, each with `self` a frame slot. `PreT` as today; `FlushesIn` the caller's Model value (`Flushes::default()` or after its earlier pushes, through those callees' functional posts). Owed by those callers (class D).
* **Post users**: the four `flushes_*` builders (`FlushesRust.stateStep` in their Model values).

## Not done

* **198 `counted`, 197 `memory`, 210 `memory_if`, 196 `memory_cols`, 195 `bytecode`.** Not started. One obstacle: all five reach `pair` through `counted` (`Model.FlushesRust.memory`, `memoryIf`, `memoryCols`, `bytecode` are `counted` of their arguments), and `counted`'s pushed vectors are `<[&[Form]]>::concat` results (199, class D, `ConcatFormT` 881 lines), which clone each `Form` by `Vec<Form>::spec_extend` (202, class D, `SpecExtendFormT` 1239 lines, two nested loops: per `Form` a terms' block, per term `Vec<usize>::clone` and the coefficient's two words). A functional `counted` therefore needs functional contracts for 202 and then 199 first: 202's `DoneT`/`TInv` extended with `FormIn [NEXT at entry, NEXT)` of the clones (each term's `TermIn` from `cloneUsizeF`, row 165, already class A, and the copied limbs), 199's `Acc` with `CoordsIn [NEXT at entry, NEXT)` of the three slices' values concatenated. With those, `counted` is short (the concat results are fresh, so `HeldIn` is immediate: their region lies above `NEXT` at entry, which bounds `self`'s buffers), and 197, 210, 196 follow by the `state_step` pattern. Estimated several hours for 202 and 199; not attempted in this batch.

## Where to look hardest

1. `StateDerivedF.ArgsIn` as the precondition (D2): `Below` at both buffers, `hi = NEXT` at entry, `lo` existential; and the argument at `flushes_jump 74` (capacity `0`).
2. `pairF_pre`'s pulled vector: the three `Form`s' region `[b + 72, NEXT)` is what `chain2` keeps (it writes `[b + 24, b + 72)`), widened to `[b, NEXT)` only after the move so that the block itself is inside the region `CoordsIn`'s `BufIn` asks for.
3. `flushesIn_keep`: element headers `ptr + 24 i` below `NEXT m` (`buf_word`, `i < len ≤ cap`) and the regions `hi ≤ NEXT m`; `BufOff` read through `self`'s kept header (`bufOff_eq`).
4. `finF`'s final `exact`: `pPostF_flushes hret1_16 rfl` gives `FlushesIn m1 (regs .x10) (pair fl ps qs)` with `ps`, `qs` the concrete lists, accepted for `PostF`'s `stateDerived fl 0 1 fn fp` by unfolding; and in `midF`, the `col` posts' `colRust (R .x11).toNat (R .x12).toNat` accepted as `colRust 0 0`, `colRust 1 0` (the executor's register values reduce).
5. `HoldsT.and_both`'s `Windows` conjunct for the second contract (`he.2 ▸ hw`, as `and_post` had it).

## Coordinator note (merge)

Review R1-1: `formal/rv64mc-safety` already had `Proof/Layout/FormAddGB` (track B1e) calling `FormAddG.HoldsT.exists_ghost (i := i)`, which the move deleted. The merge keeps that name as a wrapper in `FormAddG` forwarding to `Rv64mc.HoldsT.exists_ghost (f := i)`, so both tracks build. 195 also calls 202 directly; 202 also needs `Vec<Form>::reserve` (169).

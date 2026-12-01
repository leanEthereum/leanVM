# Defence: wave 8, track B0 (design and prototype for `MainSpecB`)

- Worktree `/home/devops/leanEthereum/leanVM-t3`, branch `formal/rv64mc-boolb-b0`.
- Base `328df523c` (the briefs' commit on `95018714d`). Head `a9c5f20ce`.
- Commits:
  - `5eabddcb4` feat(formal): rv64mc's narrowed-stop vocabulary (HoldsB), alloc under Fits, fold_row with no abort
  - `df2c984aa` feat(formal): rv64mc's Box::new_uninit under Fits, its heap use and BudgetStop at the image
  - `df31f846f` feat(formal): rv64mc's novel_basis with no abort under a heap budget, over reserve's stated second contract
  - `a9c5f20ce` docs(formal): rv64mc's second contracts toward MainSpecB: the recipe, README

Paths below are relative to `formal/rv64mc/`.

## Summary

The design chosen: **"fit-style" second contracts** (`HoldsT` with no stopping set, the precondition ruling out every abort, with `Fits env B` for an allocating function) plus one new generic theorem, **`HoldsT.within`**, which derives every function's heap use (`NEXT' ≤ NEXT + B`) from its contracts at lower heap ends, so no proof ever bounds `NEXT` by hand. `BudgetStop` (abort only when the heap at entry cannot hold `B`) is derived (`HoldsT.budget`), not proved per function. Prototyped and at the image: `alloc`, `Box::new_uninit`, `fold_row`. Proved generically over a stated callee contract (`Vec::reserve`, owed by T1): `novel_basis`. Not done: `eq_kernel` (plan below).

## Decisions

### D1. Fit-style contracts, `BudgetStop` derived

- **What.** `Core/HoldsB.lean`: `Fits env B regs m := NEXT + B ≤ heapEnd`; `BudgetStop env B := a0 = 2 ∧ heapEnd < NEXT + B` (entry `NEXT`); `BudgetStop.abort` (weakening to `AbortStop`); `HoldsT.budget` (a total contract with `AbortStop` and the contract under `Fits` with no stop give the `BudgetStop` contract, by a case split on `Fits` at the entry). Second contracts are `HoldsT env p i need (Pre ∧ ... ∧ Fits env B) Post Out` with the default (empty) `Stop`.
- **Why.** The scoping report proposed stop-style (`Stop := BudgetStop`) per function. Both compose by the same accounting (`NEXT_i + b_i ≤ NEXT_0 + B_0` at each call), but only fit-style contracts survive lowering the heap end (D2): at a lower heap end `alloc` would return a block past it, so a stop-style `alloc` contract is false there, while under `Fits` it holds (D3). Fit-style is also what the call sites need: below `main`, every verifier function is called after decoding succeeded, with the heap's margin known, so the caller checks `Fits`; `BudgetStop` is only for a function whose budget nobody checks, and it comes free from `HoldsT.budget`.
- **Claims.** (a) No existing statement or proof changed: `git diff 328df523c..a9c5f20ce --stat` lists only new `.lean` files, `README.md` (3 lines) and `notes/total-correctness.md` (appended section). (b) `HoldsT.budget` and `BudgetStop.abort` are generic and used at the image (`Table/BoolB0.boxNewUninitBudget`).
- **Evidence.** `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Core.HoldsB Rv64mc.Proof.Runtime.WinB Rv64mc.Proof.Runtime.AllocB Rv64mc.Proof.Runtime.BoxNewUninitB Rv64mc.Proof.Runtime.ReserveB Rv64mc.Proof.Whir.FoldRowB Rv64mc.Proof.Whir.NovelBasisB Rv64mc.Table.BoolB0` -> `Build completed successfully (5232 jobs).`, no warning from these modules (rerun with the output grepped for the module names: empty).

### D2. `HoldsT.within`: heap use from the contracts at lower heap ends

- **What.** `Env.lowerHeap env h` (heap end `h` if no higher, `layout` kept), `Windows.lowerHeap`, `Env.lowerHeap_heapEnd`, and `HoldsT.within`: from `h : HoldsT env p f need (Pre env) Post Out Stop`, a family `hl : ∀ hE, HoldsT (env.lowerHeap hE) p f need (Pre (env.lowerHeap hE)) (Post' hE) (Out' hE)` (no stop), and `hpre` (the entry's full `HoldsT.pre` at `env` with `NEXT + B = hE` gives `Pre` at the lower end), it concludes the contract at `env` with `Post ∧ NEXT' ≤ NEXT + B`. Proof: at an entry where `NEXT + B ≤ heapEnd`, convert the lower-end contract to a partial one (`TContract.contract`, its stop empty) and combine it with `h` (`TContract.and_contract`, same context, so `hstep` is the identity); the lower end's frame gives `NEXT' ≤ NEXT + B`. Where `NEXT + B > heapEnd`, `h`'s own frame gives `NEXT' ≤ heapEnd < NEXT + B`.
- **Why.** The heap budget threads through every allocating function, so a caller must know each callee's growth of `NEXT`, including non-allocating callees (`E::mul`, `base_mul`, `memcpy`): `env.Frame` lets `NEXT` grow arbitrarily (`MayWrite` contains `nextAddr` unconditionally). Without `within` every one of the ~229 functions would need a hand-proved `NEXT` bound (the 63 that never reach `halt` too, which the scoping report said "need nothing"). The machine (`rvIsa`, `stmtCtx`, `WinOk p`) does not depend on `env`, so the contract at a lower heap end describes the same runs. Rejected: a `NEXT` conjunct in every loop invariant and post, proved by stepping.
- **Claims.** (a) `within` needs only that the callee's `Table` theorem is over every `env` with facts that do not read `heapEnd`: `FieldT.ClmulTable`, `DataRef.InData` and `hnext` read `data` and `nextAddr`, which `lowerHeap` keeps, so `Table/BoolB0.foldRowW` and `boxNewUninitW` instantiate the family by passing the same hypotheses at `env.lowerHeap hE` (definitional). (b) `hend : heapEnd = 0x78000000` is such a fact: every `Table` theorem that takes it (all allocating ones through `RuntimeT.alloc`) cannot feed `within`; D3 removes it. (c) `within` is sound only because `hl` holds for **every** `hE`; it is instantiated at `hE = NEXT + B` of the entry.
- **Evidence.** `HoldsT.within` builds with `#guard_msgs` pinning `[propext, Classical.choice, Quot.sound]` (`Core/HoldsB.lean` foot). Used at the image: `Table/BoolB0.foldRowW` (budget `0`: `NEXT` kept by `fold_row`), `boxNewUninitW` (budget `87`).

### D3. `alloc` under `Fits`, at every heap end up to `HEAP_END` (`AllocB`)

- **What.** `Proof/Runtime/AllocB.lean`: `allocBudget = size + 7`, `AllocSpecB` (`AllocPre ∧ Fits env allocBudget` to `AllocPost`, no stop), `total` (its hypotheses: `NEXT`'s data reference and `halt`'s `Aborts`, **no `hend`**), `AllocStop.budget` (`AllocStop` is a `BudgetStop` of `allocBudget`). `Table/BoolB0.allocB`.
- **Why.** `AllocSpecT` needs `heapEnd = 0x78000000` because the code compares with the constant `HEAP_END`. Under `Fits` the block ends at most at `heapEnd ≤ 0x78000000` (`Windows.heapEnd_le`), so the compare takes the storing branch whatever `heapEnd` is; the abort branch is closed by `omega` from `Fits`.
- **Claims.** `allocB`'s only hypothesis is `hnext`, an environment fact in `notes/total-status.md`'s legend; `+ 7` covers rounding `NEXT` up to a multiple of `8` (`roundUp_toNat`).
- **Evidence.** `lake build ... Rv64mc.Table.BoolB0` above; `#guard_msgs` on `AllocB.total` and `Table.BoolB0.allocB`.

### D4. `Placed`: what `within` asks of a precondition (`WinB`)

- **What.** `Proof/Runtime/WinB.lean`: `Placed env m a n := a + n ≤ NEXT ∨ stackLimit ≤ a`; `InWin.lower`, `RawVecT.lower`, `VecT.lower`.
- **Why.** `InWin` reads `heapEnd` (`a + n ≤ heapEnd` in the heap window), so at the lower end `NEXT + B` a heap pointer passed to the function must lie below `NEXT` at entry. Every pointer the image passes is allocated or on the stack; `Live`, `BufT`, `Owned` read `NEXT`, not `heapEnd`.
- **Claims.** A second contract whose `Pre` holds `InWin` of a heap pointer adds `Placed` for it (`FoldRowB.PreB`'s rounds). A header in the caller's frame needs nothing (`x2 ≤ ptr` and `stackLimit ≤ x2`, `FoldRowB.preB_lower`).

### D5. `fold_row` with no abort (`FoldRowB`), at the image

- **What.** `Proof/Whir/FoldRowB.lean`: `PreB = PreT ∧ len = 2^rounds ∧ (rounds = 0 ∨ Placed rounds)`, `specB` (post `True`, `Out` as `FoldRowT`, no stop); invariants `OInvB = OInv ∧ x8 = 2^k`, `BInvB = BInv ∧ x19 = 2^(k + 1)`, `ExitInvB = ExitInv ∧ x8 = 1`, the inner loop's `h = 2^k` as a hypothesis (`c`, `h` are its parameters); `exit_ok`, `inner`, `body`, `outer`, `total_raw`, `total`; `preB_lower`. `Table/BoolB0.foldRowB`, `foldRowW`.
- **Why.** The only abort to rule out is `assert_eq!(values.len(), 1)`; the inner loop's bounds check already fails on no path in `FoldRowT`'s invariant (`2 i + 1 < 2 h ≤ c`), which `rv_symT`'s closer finds by itself: a `try (exfalso; ... omega)` line I wrote for it never ran (the linter reported it unused) and was removed.
- **Claims.** (a) The diff to `FoldRowT`'s scripts is the three invariant conjuncts, their establishment in `body`/`outer`/`total_raw` (`case refine_20`/`refine_26` lines), the assert's refutation in `exit_ok` (one line), and `body`'s "no pair" path becoming `exfalso` (`2^k ≠ 0`). (b) `PreB` at the call sites (`python3 campaign/scripts/sites2.py foldRow`): two sites in `verify_whir`'s closure 74 (instructions 501 and 736), `a0 = sp + 0x228` / `sp + 0x1e8` (a header in the caller's frame: `PreT`'s `x2 ≤ x10`, and `Placed` not needed), `a2 = x26` (the rounds' buffer, allocated earlier in closure 74: `Placed` by the left disjunct), `len = 2^rounds` from the Merkle shape (lanes `2^fold_count`, `leaf_words` 64 at level 0 and `2·2^fold` below, scoping report 1.2), owed by T6 with T3's `merkle` shape. (c) Post: closure 74 uses only the frame and `NEXT` kept (`foldRowW`'s `0` budget) for its own accounting.
- **Evidence.** `lean-check.sh Rv64mc/Proof/Whir/FoldRowB.lean` -> no error, 17 s, 4.0 GB; `#guard_msgs` on `FoldRowB.total`, `Table.BoolB0.foldRowB`, `foldRowW`.

### D6. `Box::new_uninit` (an allocating function) under `Fits` and `BudgetStop`, at the image

- **What.** `Proof/Runtime/BoxNewUninitB.lean`: `boxBudget = 87`, `BoxNewUninitSpecB` (`Fits` to `BoxNewUninitT`'s post, no stop), `total` (over `AllocSpecB`), `budgetT` (the `BudgetStop` contract from `BoxNewUninitT`'s and this, by `HoldsT.budget`). `Table/BoolB0.boxNewUninitB`, `boxNewUninitW` (`NEXT' ≤ NEXT + 87`), `boxNewUninitBudget` (no precondition, `Stop := BudgetStop env boxBudget`).
- **Why.** The brief asked for one allocating function under `BudgetStop`; this one has a dead abort beyond `alloc`'s (the null check's `panic_nounwind_fmt`, closed from `AllocPost`'s block at or above `NEXT ≥ 0x10000000`).
- **Claims.** Its call site (`sites2.py boxNewUninit`): `walk` (instruction 633); `Fits 87` is `walk`'s budget's business (T9).

### D7. `novel_basis` with no abort under a heap budget (`NovelBasisB`), over `reserve`'s stated contract

- **What.** `Proof/Runtime/ReserveB.lean` (stated only): `reserveBudget size = (2 cap + len + additional + 8) size + 7`, `ReservePreB` (`ReserveSpecT`'s, the capacity's bytes `< 2^63` with that room, `Fits`), `ReservePostB` (`ReserveSpecT`'s, and `cap' ≤ 2 cap ∨ cap' ≤ len + additional ∨ cap' ≤ 8`), `ReserveSpecB`, `ReserveSpecBW` (with its heap use). `Proof/Whir/NovelBasisB.lean`: `nbBudget = 400 count + 160 len(what) + 16`, `PreB = PreT ∧ count ≤ 2^len(what) ∧ Fits`, `specB`; invariant `Ext` at `k` values left (length `2^(len(what) - k)`, `1` or `< 2 count`, capacity `≤ 8 ×` length, `NEXT ≤ NEXT_0 + 15 + 176 (len - 1) + 149 passes`), `Pass` inside a pass; `fin_ok`, `inner`, `app`, `outer`, `total`; linear lemmas `lin_alloc`, `lin_tmp`, `lin_reserve`, `lin_next`, `lin_X`, `pow_step`. Callees taken with their heap use: `alloc` (`AllocSpecB` + `allocBudget`), `reserve` (`ReserveSpecBW`), `base_mul` and `memcpy` with budget `0`.
- **Why.** It is the prototype of heap threading through a loop. Per pass with basis length `n` and capacity `c ≤ 8 n`: the products' block `8 n + 7`, their `reserve` (room, but charged `24 n + 71` by the stated budget), the basis's `reserve` `(2 c + 2 n + 8) 8 + 7 ≤ 144 n + 71`: at most `176 n + 149`, and the sum over passes is below `352 count + 149 len(what)` since the last doubling starts below `count`. The capacity bound `≤ 8 ×` length is kept because `reserve`'s new capacity is at most `max(2 cap, len + additional, 8)` (Rust's `grow_amortized`: `max(cap * 2, required)`, then `max(MIN_NON_ZERO_CAP, ·)`, `MIN_NON_ZERO_CAP ≤ 8`). The `assert!`: at the break the branch gives `len ≥ count`; at exhaustion `len = 2^len(what) ≥ count` (`pow_step`). The tightness at `mu = 2` the scoping report mentions is a call-site fact (`count ≤ 2^(mu + 1)`), not one of `novel_basis`'s.
- **Claims.** (a) The paths to `panic_fmt` (the `assert!`), `handle_error` and `panic_nounwind_fmt` (the products' allocation's null and overflow checks) are closed by `rv_symT` against the extended invariant and `Fits`; the remaining goals are the `Fits` of the three allocating calls and the invariant's re-establishment. (b) `inner` (`NovelBasisT.inner`, which has no abort) had to be restated to carry `NEXT`'s bound through `base_mul` (`Pass`). (c) `omega` over a part's full context timed out at `whnf` (200000 heartbeats) on the budget goals; the linear lemmas avoid that without raising heartbeats. (d) `PreB` at the call site (`sites2.py novelBasis`): `novel_eval` (instruction 11), `a0 = sp` (its slot), `a1, a2` = `what` (`Subspace::at`'s `mu + 1` values), `a3` = the coefficients' length; `count ≤ 2^len(what)` and `Fits` are owed by `novel_eval`'s and closure 74's second contracts (T6). (e) Post: `PostT` as `NovelBasisT` (`novel_eval` reads the length and buffer); the heap use, by `within` at its `Table` instance, feeds closure 74's accounting.
- **Evidence.** `lean-check.sh Rv64mc/Proof/Whir/NovelBasisB.lean` -> no error or warning, 21 s, 4.1 GB; `#guard_msgs` on `NovelBasisB.total`. No `Table` instance: `ReserveSpecB` is not proved (Not done).

### D8. Docs

`README.md` (Core, Proof, Table bullets) and a section "Second contracts with no abort, toward `MainSpecB`" in `notes/total-correctness.md` (the recipe in short). No row in `notes/status.md`: that ledger is the partial campaign's, and none of these is a partial proof; summary counts are left to the merge as the brief says.

## The recipe (for the later tracks)

1. **State** `specB env p i need := HoldsT env p i need PreB PostB Out` with no `Stop`: `PreB` = the total `PreT`, the shape facts that refute its aborts (lengths, small integers, the transcript's `ground`), `Placed` for every heap pointer under an `InWin`, and, if it allocates, `Fits env B` with `B` a loose closed form over the arguments (the margin is more than 25 times). `PostB` = `PostT` plus what callers' aborts or budgets need (lengths returned; a capacity bound for a vector that grows in a loop). A functional fact that `MainSpec`'s partial contract proves can be added to the post by the existing `HoldsT.of_holds`, not reproved.
2. **Prove** by copying the `T` proof: reuse its definitions and memory lemmas, restate the parts with `OInvB = OInv ∧ Ext`, take every callee with its heap use (`HoldsT.within`'s post: `alloc` via `AllocSpecB`, others' `specB`, non-allocating ones' `T` contract with budget `0`). Pass `hstop` of `False` type to parts (or none when no callee can stop). Expect `rv_symT` to close most abort paths once the invariant has the fact; prove the rest as `False` from the branch condition. The goals left are `Fits` at each allocating call and the invariant's re-establishment: state them as small linear lemmas, since `omega` over a part's context can time out.
3. **The heap through a loop**: `Ext` bounds `NEXT` by the passes done (a closed form in the loop counter); each allocating call's `Fits` follows from `Ext`, the entry's `Fits` and the branch's progress fact; after the call, the callee's heap use re-establishes `Ext`. A part without allocation that `Ext` must cross is restated with a frozen bound (`Pass`).
4. **Instantiate**: the `Table` theorem over every `env` with facts that do not read `heapEnd` (never `hend`: use `AllocB`), then `HoldsT.within` (family = the same `Table` theorem at `env.lowerHeap hE`; `hpre` by `VecT.lower`, `InWin.lower` with `Placed`) to give callers the heap use. Where no caller checks the budget, `HoldsT.budget` gives `BudgetStop`.

**The partial-contract route** (`noAbortCtx`, `TContract.narrow_stop`) is not simpler for any function that has a total proof (all 229): the copy route reuses the total proof's measures and `WinOk` for free, and the partial route would add a combinator and a fresh partial stepping with the same invariants. It pays only where the facts that refute an abort are functional values that `MainSpec`'s partial proofs establish anyway (T5's `tables()`/`build_layout`/`bus_layout`/`stack_offsets`, `derive_config`): there the B contract should take them from `MainSpec`'s partial contract by `HoldsT.of_holds`, which needs no new combinator. So: B proofs by copy everywhere, partial contracts only as the source of functional facts.

**Estimate from the prototype's cost** (one worker, wall clock, including iteration): `HoldsB` + `WinB` 45 min; `AllocB` 10 min; `BoxNewUninitB` 15 min; `FoldRowB` 30 min (341 lines, ~85% copied); `NovelBasisB` 80 min (527 lines, 10 memory lemmas reused). By class of the 166 functions:

| class | functions (about) | per function | total |
| --- | --- | --- | --- |
| no allocation, panic sites (`dot`, `eq_eval`, `fold_row`, `Scaled::mul`, `sumcheck_round_poly`, ...) | 30 | 0.5 h | 15 h |
| runtime monomorphs (T1, shared bodies) | 49 | 0.3-0.5 h | 15-25 h |
| allocating loops of 100-300 instructions | 75 | 1-2 h | 75-150 h |
| the ten largest (`walk`, closure 74, `verify_bus_balance`, `verify_keccak`, `table_sumcheck`, `build_layout`, `verify_layer`, `verify_gkr_grand_products`, `flushes_keccak`, `main`) | 10 | 4-10 h | 40-100 h |

About 150-290 worker-hours, plus the shared prerequisites the prototype does not touch (T5's `LayoutOk`, `StackClaimsOk`, `main`'s decoder invariant), whose cost the scoping report's estimate stands for. In lines, about 0.6-0.9 times the total campaign's (below the scoping report's 0.8-1.2) because the heap use costs nothing per function (`within`), the 63 functions that never reach `halt` need only a `within` wrapper at their `Table` instance where a caller needs their heap use (5-10 lines, plus `Placed` in the precondition), and most abort paths close automatically.

## Not done

- **`eq_kernel`** (not started, time): the plan is `NovelBasisB`'s. Stated callee contracts needed: `from_elem::<E>` under `Fits` (budget about `64 n + 160` with `reserve`'s stated budget) and `Scaler::new` (its `Scaled` table, a constant budget about `24000`); `nbBudget`'s analogue `64 · 2^len + 160 + 24000 · len`, which `Fits` alone bounds so that `len < 26` (so `1 << (len & 63) = 2^len` and the `2 << i ≤ N` check of `Loops.outer` holds for `i < len`); `Ext` with `NEXT ≤ NEXT_0 + 64 N + 160 + 24000 i`; `Loops.inner` restated (it takes `hstop` of `AbortStop` type for its continuation) to carry the bound through `Scaler::mul` (budget `0`). Estimated 1-1.5 h.
- **`NovelBasisB`'s `Table` instance**: waits on `ReserveSpecB`'s proof (T1: `reserve`, `do_reserve_and_handle`, `grow_amortized`, `finish_grow` under `Fits`, each a copy of its `T` proof with the capacity-overflow `handle_error` refuted by the precondition's `< 2^63`).
- **`MainSpecB`'s docstring caveat** about `env` (scoping report section 0): not changed, `Final/*` is not to be edited (W8common); the end proof should target `MainSpecB Rv64mc.env …`.

## Where to look hardest

1. `HoldsT.within` (`Core/HoldsB.lean`): that the family hypothesis `hl` is used only at `hE = NEXT + B` of the same entry, and that its `hpre` (now given the entry's full `HoldsT.pre`) cannot be discharged vacuously; `Env.lowerHeap`'s `if` when `hE` is above the heap end.
2. `AllocB.total`'s claim to hold at every heap end up to `HEAP_END` (the abort branch closed by `Fits` and `heapEnd_le`).
3. `ReserveB.ReservePostB`'s capacity bound and `reserveBudget`: stated, not proved; true of Rust's `grow_amortized` by reading (new capacity `max(2 cap, len + additional, MIN_NON_ZERO_CAP ≤ 8)`, one block through the bump allocator's `realloc` = `alloc` + copy).
4. `NovelBasisB`'s budget arithmetic (`Ext`, the `lin_*` lemmas) and that `app`'s exit path really has `k = 1` (from the cursor reaching the end).
5. `Table/BoolB0.foldRowW`/`boxNewUninitW`: the `env.lowerHeap hE` instances take the same environment-fact hypotheses by definitional unfolding.

## Amendments, round 2

Head `e91b54b9b` (one commit on `a9c5f20ce`).

- **R1-1 (fixed).** `NovelBasisB.PreB` adds `((regs .x12).toNat = 0 ∨ Placed env m (regs .x11) (8 * (regs .x12).toNat))` as its last conjunct; new `NovelBasisB.preB_lower` (the slot `Owned`, below `NEXT` or at or above `x2 = top ≥ stackLimit`; `what` by `InWin.lower` with the new conjunct; `Fits` at `env.lowerHeap (NEXT + nbBudget)` by `Env.lowerHeap_heapEnd`). `total`'s `hpre_13`/`hpre_14` became `hpre_14`/`hpre_15`; nothing else changed. At `novel_eval`'s call (instruction 11), `what` is `Subspace::at`'s `Vec` (a `Live` buffer allocated earlier by closure 74), so `Placed` by its left disjunct; owed by T6 with the rest of `novel_eval`'s precondition.
- **R1-2 (fixed).** `#guard_msgs` pin on `Table.BoolB0.boxNewUninitB`.
- **R1-3 (partly).** `hcp`'s shape is now shown dischargeable at the image: `Table.BoolB0.memcpyW` (`within` on `CopyUseT.memcpy`, budget `0`, the destination `Placed`). `hbm` is the same with `FieldT.baseMul` (no `Placed` needed, its precondition is `True`); `hac` waits on a `within` wrapper of `allocB` (trivial: `AllocPost` already gives `NEXT'`), and the instance on `ReserveSpecB`'s proof.
- **R1-4 (fixed).** `WinB.CopyPreT.lower`; `WinB`'s docstring and the notes say that every precondition reading `heapEnd` needs a `.lower` (through `InWin`, or written out by hand as `CopyPreT`), and that `heapEnd ≤ q` lowers for free.
- **R1-5 (fixed).** Notes: the top step (case split on `decodeInput`, `MainSpecT.mono_stop` on `none`, a stop-free contract with `decodeInput = some _` at `Rv64mc.env` otherwise; `verify_execution`'s budget uniform over the sizes it checks itself; `BudgetStop` plays no part).
- **R1-6 (fixed).** Notes: a non-allocating function keeps `NEXT` from its total contract only if that has no stop (`memcpyW`), else from its second contract (`foldRowW`).
- **`eq_kernel`: deferred** (budget). The plan in "Not done" stands.
- **Evidence.** `lake build Rv64mc.Core.HoldsB Rv64mc.Proof.Runtime.WinB Rv64mc.Proof.Runtime.AllocB Rv64mc.Proof.Runtime.BoxNewUninitB Rv64mc.Proof.Runtime.ReserveB Rv64mc.Proof.Whir.FoldRowB Rv64mc.Proof.Whir.NovelBasisB Rv64mc.Table.BoolB0` -> `Build completed successfully (5232 jobs).`, no warning from these modules; no Lean line over 120 characters; `git status` clean.

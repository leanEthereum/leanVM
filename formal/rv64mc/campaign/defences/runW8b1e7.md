# Defence: wave 8, track B1e (MainSpecB: layout), batch 7

- Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b1e7`.
- Base `2c1e949fd`. Head `ad5351d24`.
- Commits:
  - `b31274b17` feat(formal): rv64mc's Flushes::pair with no abort, budget one grow_one per vector
  - `ae25ae275` feat(formal): rv64mc's Flushes::state_derived with no abort, budget sdBudget
  - `ad5351d24` feat(formal): rv64mc's Flushes::state_step with no abort, budget ssBudget

Paths are relative to `formal/rv64mc/`. The brief `taskW8b1e7.md` is on `formal/rv64mc-safety` (`6878ed880`), not on this branch's base; I read it from the main checkout.

## Summary

| # | function | what | where |
| --- | --- | --- | --- |
| 200 | `Flushes::pair` | `PairT.SpecT` with no stop, under `Fits` of `pairBudget` | `Proof/Layout/PairB` (`g24`, `pairBudget`, `GrowVW`, `PreB`, `SpecB`, `callB`, `storesB`, `midB`, `total`, `preB_lower`, `within`); `Table/BoolB1e7.pairB`, `pairW` |
| 194 | `Flushes::state_derived` | `StateDerivedT.SpecT` with no stop, under `Fits` of `sdBudget` | `Proof/Layout/StateDerivedB` (`sdBudget`, `AllocW`, `PFB`, `pfB_of`, `PreB`, `SpecB`, `next_chain1`, `next_chain2`, `pairBudget_chain2`, `finB`, `midB`, `PreBS`, `total`, `formsT_lower`, `elems_below`, `vecFormT_lower`, `elemsHeldT_lower`, `flushesFormT_lower`, `preB_lower`, `within`); `BoolB1e7.stateDerivedB`, `stateDerivedW` (at every `e₀.lowerHeap h`), `stateDerivedBE`, `stateDerivedWE` (plain `env`) |
| 205 | `Flushes::state_step` | `StateStepT.SpecT` with no stop, under `Fits` of `ssBudget` | `Proof/Layout/StateStepB` (`ssBudget`, `PreB`, `SpecB`, `pairBudget_keep`, `SPreB`, `PreBS`, `total`, `preB_lower`, `within`); `BoolB1e7.stateStepB`, `stateStepW`, `stateStepBE`, `stateStepWE` |
| 198, 197, 210, 196, 195 | | not done | see Not done |

All 10 `Table/BoolB1e7` theorems, and `PairB.total`, `StateDerivedB.total` and `StateStepB.total`, pin `#guard_msgs in #print axioms` at `[propext, Classical.choice, Quot.sound]`.

## Decisions

### D1. 200 (`PairB`): the parts copied with a `NEXT` hypothesis, not run at a lowered heap end

- **What.**
  - `pairBudget regs m = g24 cap(push) + g24 cap(pull)`, with `g24 c = (3 c + 9) 24 + 7`. This is `GrowOneB.growOneBudget 24` at each vector's capacity at entry (`rvCapAt v = v`).
  - `GrowVW` is exactly the type of `BoolB1a2.growOneVecFormW`: `GrowOnePreB` and the post with `NEXT' ≤ NEXT + growOneBudget`.
  - `callB`, `storesB` and `midB` are `PairT.call`, `stores` and `mid` copied, with three changes:
    - `hstop` is dropped;
    - `hg` is `GrowVW`;
    - each takes one more hypothesis, `NEXT M + g24 cap(pull at entry) ≤ heapEnd`.
  - `storesB` passes that hypothesis on through `hnext`: its stores keep `NEXT`. `midB` passes it on unchanged, because it does not touch memory.
  - `callB` adds one goal over `call`, `grow_one(self.pull)`'s `Fits`. That goal is the hypothesis, by `hI_20` (the pull capacity at 60 is the entry's).
  - `total` is `PairT.total` with `hpre_30` (new: `Fits`), `31` (`h16`) and `32` (`Windows`) renumbered. It has three new goals:
    - the first `grow_one`'s size bound `(3 cap + 9) 24 < 2^63`, from `Fits` and `Windows.heapEnd_le`;
    - the first `grow_one`'s `Fits`;
    - the hypothesis owed to `midB` in each branch. With room it is `NEXT` kept by the prologue. When full it is `hret1_24`, the grow's bound.
  - The renumbered post indices are `hret1_23 → hret1_25` (code), because `GrowOnePostB` adds `CapBound` and the `NEXT` bound.
  - `PairT.fin` is reused unchanged, since it calls nothing.
- **Why not the lowered-heap route of `AddScaledB.outerB`.** `PairT.mid` and `stores` call `call` directly, and `call` takes `hstop : AbortStop → Q`, which a no-stop proof cannot supply. So these parts have to be copied whichever route is taken. Once they are copied, carrying one `NEXT` hypothesis costs two lines.
- **Claims.**
  - `PreB = PreT ∧ Fits pairBudget`. There is no other new conjunct: the size bound below `2^63` follows from `Fits` (the budget is at most `heapEnd ≤ HEAP_END`).
  - The budget charges both grows whether or not each vector is full. It is an upper bound, and a Model-free function of `self`'s two capacity words.
  - `preB_lower`: `self`'s two headers lie on the stack (`StackObj` with `x2 = top ≥ stackLimit`), so `Placed.of_stack`. `StackObj`, `BufsApart` and `Apart` are env-free.

### D2. `PFB` (`pair` over a `Flushes` of `Form`s) from `PairB.SpecB`

- **What.** `StateDerivedB.pfB_of` is `PairFormT.SpecT.of_pairT`'s `Isa.TContract.mono` applied to `PairB.SpecB`, with `Fits` threaded through the precondition.
- **Claims.** The precondition is `PPre ∧ Fits pairBudget`, and the postcondition is `PPost`, as `StateDerivedT` seals them.

### D3. 194 (`StateDerivedB`): segments copied, each callee by its no-abort contract

- **What.**
  - `sdBudget = 376 + pairBudget`. The `376` is `2 · 79` (`alloc` of `72`, `allocBudget = 72 + 7`), plus `2 · 47` (`constant`), plus `2 · 62` (`col`).
  - `finB`, `midB` and `total` are `StateDerivedT`'s `fin`, `mid` and `total`, with the callees through these contracts:
    - `AllocW` (the type of `BoolB1a.allocW`);
    - `LayoutLimbB.ConstBF` and `ColBF` (the aligned posts `FormAl`, plus `SelfV`, plus the heap use);
    - `PFB`.
  - Each segment takes `NEXT M + rest ≤ heapEnd`: `250 + pairBudget regs m` in `midB` and `pairBudget regs m` in `finB`.
  - Each call's `Fits` goal is closed from the previous call's bound (`n1`, `n3`, `n4`, `n5`).
  - The stores between calls keep `NEXT`. The executor's heap mode had already simplified `NEXT` at the stores inside a segment. At the segment boundaries `next_chain1` and `next_chain2` apply. They hold because `B + 72 ≤ heapEnd ≤ nextAddr < stackLimit`, so no store hits `nextAddr` (`Env.layout`).
  - `pair`'s `Fits`: `pairBudget R' (chain2 M B top) = pairBudget regs m` (`pairBudget_chain2`). `self`'s header lies at or above `top`, which `chain2` and the frame keep.
  - The `panic_nounwind_fmt` branch is taken when `alloc` returns null. In `midB` it is refuted from `hc : r1.x10 = 0` and `AllocPost`'s `NEXT ≤ r1.x10`, with `NEXT ≥ 0x10000000`. In `total` the executor closed it.
  - Post indices shift because the callee posts carry more conjuncts:
    - `ConstBF`: the bound is `_19`, the code `_20`;
    - `ColBF`: `SelfV` is `_19` and `_20`, the bound `_21`, the code `_22`;
    - `AllocW`: the bound is `_19`, the code `_20`.
  - `preB_lower` lowers `PreT` with these lemmas:
    - `self`'s headers and `npc`'s and `nfp`'s on the stack;
    - `flushesFormT_lower`, whose held elements' headers lie in buffers below `NEXT` (`elems_below`), and whose `Form`s lie in their buffers below `NEXT` (`formsT_lower` over `AddScaledLowerB.formT_lower`);
    - `TermsApart` and `FootApart` are env-free.
- **Why.**
  - The post is the safety one, `StateDerivedT.PostT`. The functional one (`StateDerivedF.SpecF`) is a total contract with `AbortStop`, and a caller adds it by `HoldsT.and_both` or `of_holds_lower` (`Core/HoldsTComb.lean`, `RaiseB`) without a second run proof.
  - `ConstBF` and `ColBF` exist only at `e₀.lowerHeap h` with `hend` of `e₀`, because the aligned total contracts need the image's heap end. So the `Table` theorems take the form of `BoolB1e6.layoutLimbB`, plus `…E` forms through `Env.raise`.
- **Claims.** `PreB = PreT ∧ Fits sdBudget`. The budget reads only `self`'s capacities at entry.

### D4. 205 (`StateStepB`)

- **What.**
  - `ssBudget = 124 + sdBudget`.
  - The proof is `StateStepT.total`. The two `col`s' `Fits` come first. Then the `state_derived` precondition, sealed as `SPreB = StateDerivedB.PreB`, is `⟨sd_pre …, Fits⟩`.
  - `Fits` there uses `pairBudget_keep`: `self`'s words are kept by `F2`'s frame (`StateStepT.self_words`).
  - `preB_lower` uses `StateDerivedB.flushesFormT_lower`.

## New `Pre` conjuncts: which call-site fact discharges each

`python3 campaign/scripts/sites2.py <link name>`:

- **200** (`pair`): `Counted 53` (`x10 = s4`, `x11 = sp`, `x12 = sp + 0x18`) and `StateDerived 72`.
  - At `StateDerived 72`, `Fits pairBudget` is discharged in `StateDerivedB.finB`, from `sdBudget`'s `pairBudget` and `pairBudget_chain2`.
  - At `Counted 53` it is owed by `counted`'s no-abort contract (not done).
- **194** (`stateDerived`): `StateStep 18` and `FlushesJump 74`.
  - At `StateStep 18`, `Fits sdBudget` is discharged in `StateStepB.total`, via `pairBudget_keep`.
  - At `FlushesJump 74` it is owed by `flushes_jump`'s no-abort contract. The budget is `376` plus `self`'s two capacities, a fact of the `Flushes` that `tables` builds.
- **205** (`stateStep`): `FlushesArith 18`, `FlushesDeref 98`, `FlushesKeccak 24` and `FlushesSet 14`, among others. At each, `Fits ssBudget` is owed by that flush builder's no-abort contract, and it again reads only `self`'s capacities.
- **`…E` pairs**: `hlo` holds of the image's environment, as in batch 6.

## New `Post` conjuncts: which caller uses each

- There is no new functional post.
- Each `…W` adds `NEXT' ≤ NEXT + budget`:
  - `pairW` is for `counted`.
  - `PairB.within` is not used by `state_derived`: `state_derived`'s own bound comes from its `within`.
  - `stateDerivedW` is for `flushes_jump`.
  - `StateDerivedB.SpecB` is used by `StateStepB.total`.
  - `stateStepW` is for the flush builders.

## Evidence

```
campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.PairB Rv64mc.Proof.Layout.StateDerivedB Rv64mc.Proof.Layout.StateStepB Rv64mc.Table.BoolB1e7
-> rc=0, Build completed successfully (6254 jobs).
```

- Warnings: the only ones in the log are the existing `Proof/Field/Reverse.lean` and `ESumBlockT.lean` module-system notes. There are none from the new modules: `grep -i warning … | grep -v 'Reverse.lean\|ESumBlockT' | wc -l` gives `0`.
- `lean-check.sh` times, each with no message:

  | file | time |
  | --- | --- |
  | `PairB` | 13.8 s |
  | `StateDerivedB` | 8.4 s |
  | `StateStepB` | 4.5 s |
  | `Table/BoolB1e7` | 2.5 s |

- No heartbeat options are set.
- `grep -n "sorry\|admit\|native_decide\|bv_decide\|implemented_by\|^axiom\|maxHeartbeats\|run_tac\|trace_state\|—\|–"` over the four new files is empty. No line exceeds 120 characters (Python character count).
- Docs:
  - `README.md`: the `Proof/` bullet (`PairB`, `StateDerivedB`, `StateStepB`) and the `Table/` list (`BoolB1e7`).
  - `notes/total-status.md`: the B rows for 200, 194 and 205, each placed before its T row in "By function", as batch 6 placed its rows.
- `git status` is clean.

## Not done

- **198 `counted`**, and the four that call it: **197 `memory`**, **210 `memory_if`**, **196 `memory_cols`** (via `memory`) and **195 `Flushes::bytecode`** (via `CountedFootT`, also `spec_extend` 202).
  - **Obstacle.** `counted` calls `<[&[Form]]>::concat` (199) twice, and there is no no-abort contract for `concat` (nor for `spec_extend` 202).
  - `concat`'s heap use is the result vector, `24 · tot + 7`, plus a clone of every `Form`'s terms and of every monomial. That is a function of the slices' `Form` values, not of words at entry.
  - `counted`'s second `concat` reads the `Form` that `col` just built (`colRust`). So its budget can be stated at entry only over the Model values of `a`, `form` and `b`. That needs P5's functional `concat` contract, or a stated `ConcatB` with a Model budget such as `Σ cloneBudget(form)`.
  - I did not state such a hypothesis this batch. Its budget shape is a design choice that should match P5's `concat` values.
  - Once `ConcatB` exists, `counted` follows `StateDerivedB`'s recipe: segments `total`, `mid` and `fin`, `col` via `ColBF`, `pair` via `PFB`.

## Where to look hardest

1. `PairB.total`'s renumbered `hpre_30`, `31` and `32`, and the two branches' `midB` hypotheses: room (`hn0`, `NEXT` kept) and full (`hret1_24` simplified, `s0`).
2. `callB`'s `Fits` goal, `rvCapAt_eq` and `hI_20`. The pull capacity at 60 is the entry's.
3. `StateDerivedB.next_chain1` and `next_chain2`: the hypotheses `B + 72 ≤ heapEnd` and `112 ≤ top - …` against `Env.layout`.
4. `pairBudget_chain2` (`finB`) and `pairBudget_keep` (`StateStepB`): `self`'s capacity words at `regs.x10` and `regs.x10 + 24`, at or above `top`, kept by the frame.
5. `midB`'s post indices (`hret4_21`, `hret5_21`, `hret5_22`, `hret4_22`) against `ColBF`'s post shape `((Post ∧ FormAl) ∧ SelfV) ∧ bound`.
6. `flushesFormT_lower` and `elemsHeldT_lower`: each held `Vec<Form>` header at `vecPtr + 24 i` with `i < len` is `Placed` below `NEXT` by `elems_below`.

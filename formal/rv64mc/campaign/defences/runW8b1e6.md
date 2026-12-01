# Defence: wave 8, track B1e (MainSpecB: layout), batch 6

- Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b1e6`.
- Base `501a30ffe`. Head `f05393c33`.
- Commits:
  - `39e98a925` feat(formal): rv64mc's batch-5 no-abort contracts at a plain env, through Env.raise
  - `2e9726949` feat(formal): rv64mc's Form::sum over the flattened option with no abort, computing formSumRust
  - `26768a953` feat(formal): rv64mc's Form::sum over the chained iterators with no abort, computing formSumRust
  - `2721cc907` feat(formal): rv64mc's layout_limb with no abort, computing layoutLimbRust
  - `f05393c33` docs(formal): rv64mc README lists batch 6's no-abort modules

Paths are relative to `formal/rv64mc/`.

## Summary

| # | function | what | where |
| --- | --- | --- | --- |
| R5-2 | batch 5's 163, 193, 204, 207 | plain-`env` forms through `Env.raise` | `Table/BoolB1e6`: `addScaledBE`, `addScaledWE`, `formAddBE`, `formAddWE`, `sumArr3BE`, `sumArr3WE`, `sumMapBE`, `sumMapWE` |
| 211 | `Form::sum` over the flattened `Option<[Option<Form>; 3]>` | P5e's functional contract with no stop, under `Fits` of `flatBudget` | `Proof/Layout/SumFlatB` (`listBudget`, `listBudget_snoc`, `listBudget_le_append`, `present_prefix`, `flatBudget`, `MemcpyN`, `PreB`, `SpecB`, `LInvB`, `loopB`, `totalS`, `total`, `preB_lower`, `within`); `BoolB1e6.sumFlatB`, `sumFlatW`, `sumFlatBE`, `sumFlatWE` |
| 203 | `Form::sum` over the chained iterators | P5e's functional contract with no stop, under `Fits` of `chainBudget` | `Proof/Layout/SumChainB` (`slice_prefix`, `DropN`, `chainBudget`, `PreB`, `SpecB`, `LInv2B`, `loop2B`, `seg2B`, `LInv1B`, `loop1B`, `totalS`, `total`, `preB_lower`, `within`); `BoolB1e6.partialDropFormN`, `sumChainB`, `sumChainW`, `sumChainBE`, `sumChainWE` |
| 209 | `layout_limb` | P5e's functional contract with no stop, under `Fits` of `limbBudget` | `Proof/Layout/LayoutLimbB` (`ColBF`, `ProdSBF`, `ConstBF`, `colBF_lower`, `prodSBF_lower`, `constBF_lower`, `limbL`, `limbBudget`, `list_39`, `list_57`, `PreB`, `SpecB`, `finB`, `p57B`, `p39B`, `p97B`, `p23B`, `totalS`, `total`, `preB_lower`, `within`); `BoolB1e6.layoutLimbB`, `layoutLimbW`, `layoutLimbBE`, `layoutLimbWE` |
| 200 and the other flush helpers | | not done | see Not done |

All 21 `Table/BoolB1e6` theorems and each new `total` pin `#guard_msgs in #print axioms` at `[propext, Classical.choice, Quot.sound]`.

## Decisions

### D1. Plain-`env` wrappers (review R5-2)

- **What.** Each `…E` theorem is `HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸ <BoolB1e5 theorem> (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hd …`. This is the recipe of `BoolB1e3.stackedBlocksBFE`. For the `SpecB` forms it is applied under the `∀` binders. The new theorems of this batch get the same pair.
- **Why.** Callers stated at a plain `env` (B0's recipe) can use them without repeating the bridge step.
- **Claims.**
  - Only `hlo : 0x78000000 ≤ env.staticLo.toNat` is added. At the image, the static data start at `HEAP_END`.
  - `hd`, `hd0` and `hd1` are `DataRef.InData env …`. They are passed unchanged for `env.raise hlo`, because `Env.raise` keeps `data` (definitional).

### D2. The budget of a sum of `Form`s: `listBudget`

- **What.** `listBudget Fs = Σ_{n < |Fs|} asBudget (formSumRust (Fs.take n)) (Fs.getD n {}).terms` (`SumFlatB`). This is the sum of each `add`'s budget at the running sum, the analogue of `SumMapB.mapBudget` without `prod`'s `70`.
  - `listBudget_snoc`: `listBudget (l ++ [f]) = listBudget l + asBudget (formSumRust l) f.terms`.
  - `listBudget_le_append`: a prefix's budget is at most the whole list's.
- **Why.** In 211 and 203, which `Form`s are summed depends on the state: the tags and the alive ranges. The budget is therefore a function of the state, `flatBudget os regs m = listBudget (flatV os m (regs .x11))` and `chainBudget fs1 fs2 regs m = listBudget (chainV fs1 fs2 m (regs .x11))`. `Fits` and `HoldsT.within` take a state-dependent `B`.
- **Claims.** It is exact for the `add`s performed. A loop's invariant carries `NEXT M ≤ NEXT m + listBudget (prefix summed so far)`. At each `add` the invariant gives `Fits` through two facts:
  - `listBudget_snoc` on the prefix extended by the present element (`present_succ`, or `slice_succ`);
  - that prefix extended by the element is a prefix of the whole list (`present_prefix`, `slice_prefix`, then `listBudget_le_append`).

### D3. 211 (`SumFlatB`): `SumFlatF.loopF`'s loop with `NEXT`

- **What.**
  - `LInvB` is `LInvF` with the bound above.
  - `loopB` is `loopF` with these changes:
    - `add` is taken through `FormAddGB.SpecGB` (no stop, `Fits` in its precondition, the heap bound in its postcondition).
    - The `hstop` argument is dropped, since there is no stopping set.
    - The `Fits` goal at `add` is discharged from `hle1` and `listBudget_snoc`. `NEXT` of `ch M …` is that of `M` (`ch_get`).
    - Each next pass's bound comes from `add`'s post `N1`. On an absent element the bound is the same (`skip_v`).
  - `totalS` takes `memcpy` through `MemcpyN` (keeps `NEXT`, `BoolB1a.memcpyN`). The loop's entry bound is `NEXT m1 ≤ NEXT m + 0` from its post `hret1_19`.
- **Claims.** `PreB = PreF ∧ Fits flatBudget`. The function has no other abort site: its only stop was `add`'s `AbortStop`.

### D4. 203 (`SumChainB`): two loops, the segment, `partial_drop`

- **What.**
  - `LInv1B` carries `NEXT M ≤ NEXT m + listBudget (slice fs1 s J)`.
  - `LInv2B` carries `NEXT M ≤ NEXT m + listBudget (part1 ++ slice fs2 s J)`.
  - `seg2B` and `loop1B`'s `hseg` continuation take `NEXT M ≤ NEXT m + listBudget part1`. In `seg2B` the stores of `cp2` are on the stack (`N1`).
  - `partial_drop` is taken through `DropN` (post `True ∧ NEXT' ≤ NEXT + 0`). `BoolB1e6.partialDropFormN` builds `DropN` by `HoldsT.within` with budget `0` over `DropT.partialDropForm_total`, as `BoolB1e.gpowW`.
- **Why.**
  - `drop_v` needs only the frame. But the total contract of `partial_drop` (`DropSpecT`, post `True`) does not bound `NEXT`, and its frame lets `NEXT` grow.
  - `loop1B` passes the bound to the segment after the drop: `N4` combines `add`'s post, the drop's `hret2_16` and `hst`.
- **Claims.**
  - `PreB = PreF ∧ Fits chainBudget`.
  - The goal order of `rv_symT` changed in two places, and I followed it:
    - in `loop1B` and `loop2B`, the `NEXT ≤ heapEnd` goal before `add` is closed automatically;
    - in `seg2B`, a `NEXT ≤ heapEnd` goal appears before the drop.

### D5. 209 (`LayoutLimbB`): `limbBudget`, the Model's list, the callees' combined contracts

- **What.**
  - `limbBudget regs _ = 202 + listBudget (limbL regs)`. `limbL` is `Model.layoutLimbRust`'s list of the sum branch at the entry's registers. The `202` is `col` (62), then `prod` (70), then `prod` (70), on the longest path (label 39, then 57). The other paths charge `47` (constant), `47 + 62` (constant and col), or `70` (label 57 entered directly).
  - Each path takes `NEXT M ≤ NEXT m + c` with `c = 0` at the entry and `132` before label 57. `finB` takes `202`.
  - The sum path also carries `hl : limbL regs = [o0, o1, o2].filterMap id`, threaded beside `hv`. The entry discharges it by `list_39` and `list_57`, which are the analogues of `limbV_39` and `limbV_57`.
  - `finB`'s `Fits` for the sum: `NEXT (ob M …) = NEXT M` (`ob_next`), `flatV_ob`, then `← hl`.
  - `ColBF`, `ProdSBF` and `ConstBF` are the no-abort contracts with heap use 62, 70 and 47, together with the functional posts `LayoutLimbF` needs (`FormAl`, `SelfV`). They are built at `e₀.lowerHeap h` by `HoldsT.of_holds_lower` from `BoolB1e.colW`, `prodW` and `constantW` at the lower end, and from `colAF_of`, `prodAF_of` and `FormT6e.constantAl` at `e₀`, as `SumMapB.prodBF_lower` is.
- **Why.**
  - The sum's budget depends on which products are present. That is a function of the registers only, so it can be stated as a Model list.
  - `limbV` alone does not determine the list. Hence `hl`.
- **Claims.**
  - `SelfV` reads the environment only through `NEXT`, so taking it from the `e₀` side is definitional at the lower end.
  - `Constant.Post` is taken from the lower side.
  - The precondition maps only raise: `InWin.raise`, plus `Windows.raise` with `e₀.heapEnd ≤ HEAP_END`.

## New `Pre` conjuncts: which call-site fact discharges each

`python3 campaign/scripts/sites2.py <link name>`:

- **211** (`sumFlattenIntoIterOptionFormN3`): `LayoutLimb 95` (`x11 = sp + 0`, the option `ob`). `Fits flatBudget` is discharged in `LayoutLimbB.finB` from `limbBudget`'s `listBudget (limbL regs)`, through `flatV_ob` and `hl`. `PreF` is as in `LayoutLimbF.finF`.
- **203** (`sumChainIntoIterFormN3IntoIterFormN2`): `FlushesDeref 68` (`x11 = sp + 0x30`). `Fits chainBudget` is owed by `flushes_deref`'s no-abort contract (track T5/T8). Its chained forms are constant forms, so the budget is a Model quantity.
- **209** (`layoutLimb`): `FlushesKeccak 269` and `281`. `Fits limbBudget` is owed by `flushes_keccak`'s no-abort contract. `limbBudget` depends only on the registers, which are the Model's lanes, flag and missing value (`Model.keccakCellRust` calls `layoutLimbRust` with them).
- **`…E` wrappers**: `hlo` holds of the image's environment (static data at `HEAP_END`). `notes/total-status.md` lists it as an open hypothesis for the E pairs.

## New `Post` conjuncts: which caller uses each

- There is no new functional post: each `…B` contract has P5e's functional post.
- Each `…W` adds `NEXT' ≤ NEXT + budget`:
  - `sumFlatW` serves future callers. `layout_limb`'s bound comes from its own `within`, and `LayoutLimbB` uses `SumFlatB.SpecB` through `finB`.
  - `sumChainW` is for `flushes_deref`.
  - `layoutLimbW` is for `flushes_keccak`.
  - `partialDropFormN`'s bound is used by `SumChainB.loop1B`, `loop2B`, `seg2B` and `totalS`.

## Evidence

```
campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.SumFlatB Rv64mc.Proof.Layout.SumChainB Rv64mc.Proof.Layout.LayoutLimbB Rv64mc.Table.BoolB1e6
-> rc=0, Build completed successfully (6234 jobs).
```

- Warnings: the only ones in the log are the existing `Proof/Field/Reverse.lean` and `ESumBlockT.lean` module-system notes. There are none from these modules (`grep -i warning … | grep -v Reverse.lean\|ESumBlockT | wc -l` gives `0`).
- `lean-check.sh` times, each with no message:

  | file | time |
  | --- | --- |
  | `SumFlatB` | 6.62 s |
  | `SumChainB` | 11.77 s |
  | `LayoutLimbB` | 11.55 s |
  | `Table/BoolB1e6` | 2.52 s |

- `grep -n "sorry\|admit\|native_decide\|bv_decide\|implemented_by\|^axiom\|maxHeartbeats\|—\|–"` over the four new files is empty. No line exceeds 120 characters (Python character count).
- Pins: 21 `#print axioms` in `BoolB1e6`, plus `SumFlatB.total`, `SumChainB.total` and `LayoutLimbB.total`.
- Docs:
  - `README.md`: the `Proof/` bullet (`SumFlatB`, `SumChainB`, `LayoutLimbB`) and the `Table/` list (`BoolB1e6`).
  - `notes/total-status.md`: rows 211, 203 and 209 in "No-abort contracts", and E pairs in rows 163, 193, 204 and 207.
- `git status` is clean.

## Not done

- **200 `Flushes::pair`** and the helpers that chain on it (198, 194, 205, 197, 210, 196, 195): not started, for budget.
  - **Obstacle.** `PairT` runs in parts: `total` (entry, first `grow_one`), `stores`, `mid`, `call` (second `grow_one`) and `fin`. They are linked by `MInv`, `SInv2` and `Cont1`, `Cont60`, `Cont2`.
    - The second `grow_one` needs `Fits` of its budget, so `NEXT` after the first `grow_one` must reach `call` through `stores` and `mid`.
    - Their continuations receive only `env.Frame`, which bounds `NEXT` from below.
  - **Plan.** The pieces exist:
    - `GrowOneB` for `Vec<Vec<Form>>` (`BoolB1a2.growOneVecFormB`, `W`);
    - budget `growOneBudget 24` at each vector's entry capacity, with `(3 cap + 9) 24 < 2^63` from `VecT`'s buffer below `NEXT`.
  - **What remains.** Either copy `stores` and `mid` with a `NEXT` hypothesis, or run them at `env.lowerHeap (NEXT m + growBudget₁)` as `AddScaledB.outerB` does. The second route needs lowering lemmas for `FlushesT`, `MInv` and `Cont*`. Every `InWin` there is of `self` (stack) or of a buffer below `NEXT` (`Placed`).

## Where to look hardest

1. `LayoutLimbB.limbL` against `Model.layoutLimbRust`'s sum branch, and `list_39`/`list_57`'s hypotheses: the same branch conditions as `limbV_39`/`limbV_57`, so the `hl` threaded to `finB` is the list actually summed.
2. `limbBudget`'s `202`: the longest call chain `col → prod → prod` (`p39B` then `p57B`). `p23B` charges `47 + 62` and `p97B` charges `47`, both within it. The `Fits` bullets in each path use `hNB`, `hfit` and the previous call's post.
3. `colBF_lower`, `prodSBF_lower` and `constBF_lower`: the post takes `Constant.Post` from the lower side and only `FormAl`/`SelfV` from `e₀` (`SelfV` reads only `NEXT`).
4. `SumChainB.slice_prefix`'s case past the list's end (`List.take_of_length_le`), and `loop1B`'s `N4`: the drop's bound `hret2_16` and `hst` at `E = J + 1`.
5. `BoolB1e6.partialDropFormN`: `within` with budget `0` over the existing total contract, at the link's `partialDrop.idx`.
6. The `…E` wrappers: `▸` over `Env.raise_lowerHeap`, and `hd` passed unchanged for `env.raise hlo`.

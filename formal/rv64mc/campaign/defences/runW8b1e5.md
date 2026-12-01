# Defence: wave 8, track B1e (MainSpecB: layout), batch 5

- Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b1e5`.
- Base `a88308a31`. Head `51a601cba`.
- Commits:
  - `af7062613` feat(formal): rv64mc's keccak_cell_lanes keeps NEXT, with its lanes
  - `cfb7979da` feat(formal): rv64mc's Form::add_scaled with no abort, computing addScaledRust
  - `f618ce52b` feat(formal): rv64mc's Form::add with no abort, computing addRust
  - `b843545ba` feat(formal): rv64mc's Form::sum over [Form; 3] with no abort, computing formSumRust
  - `51a601cba` feat(formal): rv64mc's Form::sum over the mapped triples with no abort, computing formSumRust

Paths are relative to `formal/rv64mc/`. The brief file `taskW8b1e5.md` is on `formal/rv64mc-safety` (`e5ddf9edb`), not on this branch's base; I read it from the main checkout.

## Summary

| # | function | what | where |
| --- | --- | --- | --- |
| 208 | `keccak_cell_lanes` | no stop already (P5's functional `CellLanesF`); its `within` (NEXT kept) from the returned array `Placed` | `Proof/Layout/KeccakCellLanesB` (`PreBP`, `totalP`, `preBP_lower`); `Table/BoolB1e5.cellLanesW` |
| 163 | `Form::add_scaled` | P5's functional contract with no stop, under `Fits` of `asBudget f os` | `Proof/Layout/AddScaledB` (`PreB`, `SpecB`, `OInvB`, `outerB`, `totalB`, `total`, `preB_lower`, `within`) over `AddScaledInsB.insB`, `AddScaledLowerB`, `AddScaledBudgetB`; `BoolB1e5.addScaledB`, `addScaledW` |
| 193 | `<Form as Add>::add` | P5's functional contract with no stop, budget `asBudget f os` | `Proof/Layout/FormAddB` (`total`, `preT_lower`, `preB_lower`, `within`); `FormAddGB.specGB_of` (ghosts chosen by the state); `BoolB1e5.formAddB`, `formAddW` |
| 204 | `Form::sum::<[Form; 3]>` | P5's functional contract with no stop, budget `sum3Budget` | `Proof/Layout/SumArr3B` (`totalS`, `total`, `preB_lower`, `within`, `next_cp`, `next_saved`); `BoolB1e5.sumArr3B`, `sumArr3W` |
| 207 | `Form::sum` over the mapped triples | P5's functional contract with no stop, under table indices below `2` and `Fits` of `mapBudget` | `Proof/Layout/SumMapB` (`ProdBF`, `prodBF_lower`, `lane_lt`, `loopB`, `next_entry`, `total`, `preB_lower`, `within`); `BoolB1e5.sumMapB`, `sumMapW` |
| 211, 203, 209, flush helpers | | not done | see Not done |

Every `Table` theorem and each `total` pins `#guard_msgs in #print axioms` at `[propext, Classical.choice, Quot.sound]`.

## Decisions

### D1. `keccak_cell_lanes` (208): `within` over the functional contract

- **What.** `KeccakCellLanesB.PreBP env odd := PreF env odd ∧ Placed env m a0 cellBytes`; `totalP` strengthens P5's `CellLanesF` (already `HoldsT` with no stop); `preBP_lower` lowers `CellPreT`'s `InWin` with `WinB.InWin.lower`. `BoolB1e5.cellLanesW` is `HoldsT.within` with budget `0`: post `PostF odd ∧ NEXT' ≤ NEXT + 0`.
- **Why.** The total contract has no stopping set, so only the heap use was missing (as `memcmpW`); the functional one is used so the caller (`flushes_keccak`) gets the lanes too.
- **Claims.** `PreBP` adds only `Placed` of the returned array. Both call sites (`FlushesKeccak 189`, `194`: `x10 = sp + 0x60`, `sp + 0x200`) are on the stack, so `Placed.of_stack`.

### D2. `add_scaled` (163): the parts that do not allocate run at a lower heap end

- **What.**
  - Budget (`AddScaledBudgetB`): `insCharge f os = 8 D + 7 + growCharge`, `growCharge = (3 (|f| + |os|) + 9) 40 + 7`, `D = monoBound f os` (the longest monomial of `f.terms ++ os`); `asBudget f os = |os| insCharge`.
  - `OInvB k R M := OInvF … k R M ∧ NEXT M ≤ NEXT m + t insCharge` (`t` terms taken).
  - `outerB`: each pass sets `E0 = env.lowerHeap (NEXT m + t insCharge)` and `E1 = env.lowerHeap (NEXT m + (t+1) insCharge)`, runs `searchF`, `at108F`, `at116F` at `E0` and `moveF`, `storeF` at `E1`, unchanged; their continuations' `MemOk` at `E0`/`E1` give `NEXT ≤ E0.heapEnd`/`E1.heapEnd` for free. The insertion `insB` runs at `env`.
  - `AddScaledLowerB`: raise lemmas (`frame_raise`, `vecT_raise`, `formT_raise`, `memOk_raise`, `oInvF_raise`, `post_raise`) and lower lemmas (`termsT_lower`, `formT_lower`, `memOk_lower`, `self_placed`, `preT_lower`, `args_lower`, `oInvF_lower`).
  - `insB` (`AddScaledInsB`): `insF`'s proof with `clone` through `CloneBF` (no stop, functional post, heap use `8 len + 7`), `E::mul` through `MulW` (NEXT kept), `grow_one` through `GrowW` (no stop, heap use `growOneBudget 40`). New hypotheses: `NEXT + (8 |mo| + 7) + G ≤ N1 ≤ heapEnd`, `(3 n + 9) 40 + 7 ≤ G`, `G < 2^62`; its continuation gets `NEXT ≤ N1`.
  - `ins_bounds`: from `acc.insertIdx w (mo, c) = (os.take (t+1)).foldl step f.terms`, `|mo| ≤ monoBound` (`mono_foldl_step`) and `n + 1 ≤ |f| + |os|` (`length_foldl_step`).
- **Why.**
  - Re-proving the non-allocating parts with a `NEXT` conjunct would have duplicated about 900 lines of `AddScaledF`. Lowering the environment per segment reuses them verbatim: every predicate they carry either reads `NEXT` only (`KeptOrFresh`, `SelfV`, `GapV`, `CloneV`, `OthV`, `Owned`, `BufT`, all definitionally equal at `env.lowerHeap H`, which keeps `nextAddr`) or reads the heap end only through `InWin` of objects that are the caller's (`Owned`) or inside a buffer below `NEXT` (`BufT`/`Live`), so `Placed`.
  - The clone's length is not tied to `os[t]` by `at116F`'s continuation (its `o'` is universally quantified), so the clone is charged at `monoBound`, which bounds every monomial the insertion can see (the inserted term is one of the fold's terms).
  - `grow_one` is called only when the buffer is full, so its capacity is the term count `n`; `n + 1` is the next fold's length, at most `|f| + |os|`.
- **Claims.** `SpecB` has no stopping set: `clone`'s and `grow_one`'s aborts are refuted by their no-abort contracts' preconditions (`Fits`, size below `2^63`), discharged in `insB` from the hypotheses above. `asBudget` is a Model quantity; callers bound it from the forms' sizes.
- **Evidence.** `campaign/scripts/lean-check.sh` on each: `AddScaledLowerB` `2.42 s`, `AddScaledBudgetB` `2.04 s`, `AddScaledInsB` `6.66 s`, `AddScaledB` `8.87 s`, no message. No heartbeat option.

### D3. The functional `clone` and `prod` only at the image's heap end: `of_holds_lower`

- **What.** `AddScaledInsB.cloneBF_lower` and `SumMapB.prodBF_lower` build the no-abort functional contracts at `e₀.lowerHeap h` from the B contract with its heap use there (`BoolB1a3.cloneUsizeW`, `BoolB1e.prodW`) and P5's functional total one at `e₀` (`LayoutP8P5c.cloneUsizeF`, `FormT6e.prodAl`, which need `hend`), through `HoldsT.of_holds_lower`. So the `Table` theorems are stated at every `e₀.lowerHeap h` with `hend` of `e₀`, as `BoolB1e2.stackedBlocksBF`; `within`'s family is again of that form (`Env.lowerHeap_lowerHeap`).
- **Claims.** The precondition maps raise `InWin` (`InWin.raise`) and `Windows` (`Windows.raise` with `e₀.heapEnd ≤ HEAP_END` from `hend`); the post keeps the lower env's `ClonePostT`/`Constant.Post` and takes only env-free facts (`Dst`, `FormAl`) from the `e₀` side.

### D4. `add` (193): `totalF`'s proof over `AddScaledB.SpecB`

- **What.** `FormAddB.PreB := FormAddF.PreF ∧ Fits (asBudget f os)`; `total` is `FormAddF.totalF` with `add_scaled`'s pre `ASPre ∧ Hide (ExtraB …)`; the new `Fits` goal at the call is `hpre_32` with `NEXT` of the prologue's state equal to the entry's (`hnS`).
- **Claims.** `add` allocates nothing else; its budget is exactly `add_scaled`'s with the weight `ONE`.

### D5. `sum::<[Form; 3]>` (204): ghosts chosen by the state, with the heap

- **What.** `FormAddGB`: `PreGB := APre ∧ Hide (∃ f os lo2 hi2, Extra … ∧ Fits (asBudget f os))`, `PostGB := APost ∧ Hide (∀ … Extra → SelfV … ∧ NEXT' ≤ NEXT + asBudget f os)`; `specGB_of` from `formAddW` by `FormAddG.HoldsT.exists_ghost` and the uniqueness lemmas. `sum3Budget f0 f1 f2 = asBudget {} f0 + asBudget (addRust {} f0) f1 + asBudget (addRust (addRust {} f0) f1) f2`. `SumArr3B.totalS` is `SumArr3F.totalS` with each `add`'s `Fits` discharged from the previous post's bound; `next_cp`, `next_saved`: the stores between calls are on the stack.
- **Claims.** The budget is the exact sum of the three calls' budgets at the Model's running sums.

### D6. The sum over the mapped triples (207): both bounds checks refuted

- **What.** `SumMapB.PreB := PreF ∧ (∀ t ∈ lane, t.1 < 2 ∧ t.2.1 < 2) ∧ Fits (mapBudget (mapF lane) |lane|)`; `mapBudget Fs j = Σ_{n<j} (70 + asBudget (formSumRust (Fs.take n)) (Fs.getD n {}))`. `LInvB` is `LInvF` with `NEXT M ≤ NEXT m + mapBudget Fs j`. `loopB` is `loopF` with: the two `panic_bounds_check` paths refuted by `lane_lt` (the words read at the cursor are `lane[j].1`, `lane[j].2.1`, below `2`); `prod`'s `Fits` from `mapBudget_succ`; `add`'s `Fits` at `cpS m3 M top` (`NEXT` that of `m3`, at most `NEXT M + 70`).
- **Why.** The table indices are a genuine abort site: `T0[a]`, `T1[b]` over two-word tables. The total contract reached `panic_bounds_check` under `AbortStop`.
- **Claims.** Both call sites pass constant lanes satisfying the new conjunct (see below).

## New `Pre` conjuncts: which call-site fact discharges each

`python3 campaign/scripts/sites2.py <link name>`:

- **208** (`keccakCellLanes`): `FlushesKeccak 189` (`x10 = sp + 0x60`), `194` (`x10 = sp + 0x200`). `Placed`: stack (`Placed.of_stack`).
- **163** (`addScaled`): `Form/AsAdd/Add 13` (discharged in `FormAddB.total`, `hpre_32`), `VerifyBusBalance 725`, `740` (owed by `verify_bus_balance`'s no-abort contract, track T8: `Fits` of `asBudget` of the forms it adds; `PreF` as its functional contract will give it).
- **193** (`add`): `Form/SumArrFormN3 19`, `35` (discharged in `SumArr3B.totalS`), `Flushes/MemoryIf 28`, `40`, `FlushesArith 170`, `200`, `FlushesJump 29`, `40`, `58`, `69` (owed by those functions' no-abort contracts: `Fits` of `asBudget`), and the sum loop of 207 (discharged in `loopB`).
- **204** (`sumArrFormN3`): `FlushesDeref 89` (owed by `flushes_deref`'s: `Fits` of `sum3Budget`).
- **207** (`sumMapIterTUsizeUsizeU64H42051e64`): `FlushesArith 116` (lane `d_c48_d54022a9`: triples `(0,0,0)`, `(1,1,0)`), `137` (lane `d_c72_414ecd3a`: `(0,1,0)`, `(1,0,0)`, `(1,1,1)`): every `a`, `b` below `2` (read from `Gen/Tmpl/Verifier/Layout/FlushesArith.lean`), so the table-index conjunct holds; `Fits` of `mapBudget` owed by `flushes_arith`'s.

## New `Post` conjuncts: which caller uses each

- No new functional post: each `…B` contract has P5's functional post. Each `…W` adds `NEXT' ≤ NEXT + budget`; used by: `addScaledW` by `FormAddB.total` (through `AddScaledB.SpecB` at the call, its heap bound by `within` in `formAddW`), `formAddW` by `FormAddGB.specGB_of` and so `SumArr3B`, `SumMapB`; `sumArr3W`, `sumMapW`, `cellLanesW` by the flushes' future no-abort contracts.

## Evidence (final)

```
campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.KeccakCellLanesB Rv64mc.Proof.Layout.AddScaledLowerB Rv64mc.Proof.Layout.AddScaledBudgetB Rv64mc.Proof.Layout.AddScaledInsB Rv64mc.Proof.Layout.AddScaledB Rv64mc.Proof.Layout.FormAddB Rv64mc.Proof.Layout.FormAddGB Rv64mc.Proof.Layout.SumArr3B Rv64mc.Proof.Layout.SumMapB Rv64mc.Table.BoolB1e5
-> Build completed successfully (6200 jobs).
```

- No warning from these modules (the log's only warnings are the pre-existing `Proof/Field/ESumBlockT.lean` and `Proof/Field/Reverse.lean` module-system notes).
- `lean-check.sh` times: `KeccakCellLanesB` 2.15 s, `AddScaledLowerB` 2.42 s, `AddScaledBudgetB` 2.04 s, `AddScaledInsB` 6.66 s, `AddScaledB` 8.87 s, `FormAddB` 6.78 s, `FormAddGB` 2.40 s, `SumArr3B` 9.85 s, `SumMapB` 5.81 s, `Table/BoolB1e5` 2.27 s.
- `grep -n "sorry\|admit\|native_decide\|bv_decide\|implemented_by\|^axiom\|maxHeartbeats"` over the ten new files: empty. No line over 120 characters, no em-dash or en-dash.
- Pins: `AddScaledB.total`, `FormAddB.total`, `SumArr3B.total`, `SumMapB.total`, and `BoolB1e5`'s `cellLanesW`, `addScaledB`, `addScaledW`, `formAddB`, `formAddW`, `sumArr3B`, `sumArr3W`, `sumMapB`, `sumMapW`: each `[propext, Classical.choice, Quot.sound]`.
- Docs: `README.md` (`Proof/` bullet, `Table/` list: `BoolB1e5`), `notes/total-status.md` (five rows in "No-abort contracts").
- `git status` clean.

## Not done

- **211** (`Form::sum` over `Flatten`), **203** (over `Chain`), **209** (`layout_limb`): their total contracts (`SumFlatT`, `SumChainT`, `LayoutLimbT`) are safety-only over `add`'s safety contract (`APre`/`APost`), with no value of the running sum, so `add`'s budget (`asBudget acc f`, a Model quantity) cannot be stated. They need P5's functional contracts (in progress, `taskW8p5*`), after which each is the pattern of D5 (`FormAddGB` and a sum of `asBudget` at the running sums). Not started, to avoid duplicating P5.
- **Flushes helpers** 200, 198, 194, 205, 197, 210, 196, 195: not started (budget). Obstacle for 200 `pair` (the first): `PairT`'s run (915 lines, invariants `Cont1`, `Cont60`, `SInv2`) has two `grow_one`s of `Vec<Vec<Form>>`; a no-abort contract needs a budget at the push and pull vectors' lengths (the capacity when full) and `NEXT` carried through `mid`. The segment-lowering of D2 should apply (the parts between the grows allocate nothing) but needs lowering lemmas for `FlushesT`/`MInv`. The others chain on `pair` and `concat`.

## Where to look hardest

1. `AddScaledLowerB` against the parts' hypotheses: that every predicate passed to `searchF`/`at108F`/`at116F` at `E0` and to `moveF`/`storeF` at `E1` either reads `NEXT` only (accepted definitionally) or is lowered by a lemma whose `Placed` argument is justified (`self_placed` from `Owned`; terms inside a `BufT` buffer; the clone's header at `top - 128` on the stack).
2. `outerB`'s `hback`: the next pass's bound `NEXT ≤ NEXT m + (t+1) insCharge` from `E1`'s frame (store path) and from `E0`'s (equal-monomial path, `t insCharge ≤ (t+1) insCharge`).
3. `ins_bounds` and the charge per insertion: the clone at `monoBound` (not at `os[t]`), `grow_one` at `n ≤ |f| + |os| - 1`.
4. `cloneBF_lower`/`prodBF_lower` (D3): that `of_holds_lower`'s precondition map only raises, and the post takes the lower env's frame-level facts.
5. `SumMapB.lane_lt` and the new table-index conjunct against the two constant lanes.
6. `insB`'s three new goals after `rv_symT` (clone `Fits`; `grow_one`'s size and `Fits`) and the post indices `hret1_25` (clone's bound), `hret2_18` (mul's), `hret3_24` (grow's).

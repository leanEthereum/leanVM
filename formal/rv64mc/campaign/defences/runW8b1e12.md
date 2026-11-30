# Defence: wave 8, track B1e (MainSpecB: layout), batch 12

- Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-boolb-b1e12`.
- Base `5e3cf1b66`. Head `d1aa0e473`.
- Commits (squashed per the coordinator's coarse-commit rule; the earlier `683f88dfd`, `2c9935d5c`, `632f28b38`,
  `a258551c5` no longer exist):
  - `0a5873a3f` feat(formal): rv64mc's flushes_keccak with no abort; its pb budget proved vacuous
  - `d1aa0e473` feat(formal): rv64mc's flushes_* no-abort budgets fit the heap (with its README `Table/` entry)

Paths are relative to `formal/rv64mc/`.

## Summary

| # | function | what | where |
| --- | --- | --- | --- |
| 187 | `flushes_keccak` | P5's `FlushesKeccakF.SpecF` with no stop, under `Fits` of the constant `kT bcK`; **proved vacuous** (`preB_false`): the budget exceeds `2 ^ 64` | `Proof/Layout/FlushesKeccakBudB` (budget, `pair_leK`, `loopT_ge`, `kT_big`), `FlushesKeccakPushB` (`reserve`, 12 pushes), `FlushesKeccakBcB` (`bytecode`, the two tables), `FlushesKeccakBodyB` (outer prefix, two `layout_limb`s, branch), `FlushesKeccakStepB` (`prod` and `memory` / `memory_if`), `FlushesKeccakB` (`pTB`, `innerB`, `outerB`, `totalB`, `preB_lower`, `within`, `preB_false`); `Table/BoolB1e12.flushesKeccakB`, `flushesKeccakW`, `flushesKeccakBE`, `flushesKeccakWE` |
| 175 | `tables` | not done: its budget contains `kT bcK`, so it would be vacuous too | Plan |
| 45 | `build_layout` | plan only | Plan |

`#guard_msgs in #print axioms` pins `[propext, Classical.choice, Quot.sound]` on `FlushesKeccakB.totalB`, `within`, `preB_false` and the four `Table/BoolB1e12` theorems.

## Round 2 (coordinator's follow-up)

### R2-1. The earlier `flushes_*` budgets fit the heap (`Table/BoolB1eFits.lean`)

| function | budget | value (bytes) | theorem |
| --- | --- | --- | --- |
| 189 `flushes_set` | `setB bcR mcR` | 135536 | `setFits` |
| 191 `flushes_jump` | `JT (jJ aN1 aN2 aF1 aF2)` | 13983816 | `jumpFits` |
| 190 `flushes_deref` | `DT (dJ cD sD)` | 21586532 | `derefFits` |
| 188 `flushes_arith`, opcode 0 | `arT (bcA 0#64)` | 6724603 | `arith0Fits` |
| 188 `flushes_arith`, opcode 1 | `arT (bcA 1#64)` | 6724603 | `arith1Fits` |

- Each states `budget < 2 ^ 30`, proved by `decide +kernel` (the kernel evaluates the closed budget; no tactic unfolds it). `heap_room : 2 ^ 30 < 0x78000000 - heapStart.toNat` (`Final/MainSpec.heapStart = 0x20000000`, where `NEXT` starts). So none of the four is vacuous. Values from `#eval` in a scratch file (not committed).
- Pins: `[propext, Classical.choice, Quot.sound]` on the five budget theorems, `[propext]` on `heap_room`.
- Build: `timeout 1900 campaign/scripts/lean-slot.sh --timeout 1800 lake build Rv64mc.Table.BoolB1eFits Rv64mc.Table.BoolB1e12 > bfits2.log` -> rc=0, `Build completed successfully (6504 jobs).`

### R2-2. The capacity fix: not done (scoped)

- **Where the capacity is lost.** `grow_one`'s no-abort post states `CapBound cap (cap + 1) cap'` (`GrowOneB.GrowOnePostB`), but `pair`'s posts do not carry it: `PairT.PostM` keeps only `KeptOrFresh` for each buffer. `PairB.total` builds `PostM` in `PairT.fin` from the invariants `PairT.MInv`, `SInv1`, `Cont1`, `SInv60`, `Cont60`, which hold no capacity relation, and its parts (`callB`, `storesB`, `midB`) take the post only through `hPost : PostM → Post`. So a capacity post on `pair` needs copies of those invariants and of `fin` with a `CapStep` conjunct (`cap' = cap ∨ (len = cap ∧ CapBound cap (cap + 1) cap')`), and `PairB`'s three parts and `total` re-run over them.
- **Which callers need it.** For 187 only `memory` and `memory_if` (the 26 cells) matter: `state_step` and `bytecode` run before the loops, where `pb` of the small heap used bounds the capacities (about `preT / 24`). The invariant at the cells is `cap ≤ C + 2 len + 8`, with `C` that bound and `len` growing by `1` per cell, so it needs `CapStep` from `pair` through `CountedB`, `MemoryB` and `MemoryIfB` only, each a re-run of its no-abort proof (with the functional parts for `memory` and `memory_if`) and new `Table` instances at the lowered heap. Then `FlushesKeccakStepB`'s `pMIB`/`pMB` and `FlushesKeccakBudB`'s `cellT'` take the closed charge `2 ((3 (C + 2 len + 8) + 9) 24 + 7)`, additive over the cells.
- **Why not done.** About 1500 lines of executor proofs (`PairT`'s invariants and `fin`, `PairB` 481, `CountedB` 457, `MemoryB` 290, `MemoryIfB` 262, and their `Table` instances), none started. Partial work was not committed.
- **No cheaper route.** I checked two cheaper routes. Neither breaks the compounding.
  - Tracking the buffers' bytes apart from the rest of the heap: a fresh buffer lies inside the call's heap, which is bounded only by its charge, so the bound still grows by about `4` per cell.
  - Bounding a fresh buffer's capacity by the call's charge: the capacities still about triple per call.
  So the contracts as stated allow exponential growth, and only a capacity post on `pair` rules it out.

### R3. Resume point for the capacity fix (round 3: stopped before item 1)

Nothing of the capacity fix was written; the branch is clean at `d1aa0e473`. A fresh agent starts item 1 as follows:

- `PairT.fin` builds each buffer's `KeptOrFresh` from `SInv2`'s two disjunctions: the conjunct after `M.code = m.code` (push, `hI_33`) and the 24th conjunct (pull, `hI_24`). Those disjunctions are threaded unchanged from `MInv` (`PairT` line 190) through `SInv1` (line 635), `SInv60` (line 492) and `SInv2`, by `PairB.midB`, `storesB`, `callB` and `PairT.fin`.
- **Item 1.** Copy `MInv`, `SInv1`, `SInv60`, `SInv2` (and `Cont1`, `Cont60`, `Cont2` unchanged) into a new `PairCapB`, with the fresh disjunct strengthened to `fresh ∧ len₀ = cap₀ ∧ CapBound cap₀ (cap₀ + 1) cap`, `len₀`, `cap₀` the entry's. Then:
  - The push vector's facts come from `total`'s full branch (`hret1_21`, `hret1_16`, and the `CapBound` conjunct of `GrowOnePostB`, after `hret1_22`).
  - The pull vector's facts come from `callB`'s full branch.
  - The room branches take the kept disjunct.
  - Copy `fin` with a post `PostM ∧ CapStep m m' (x10) ∧ CapStep m m' (x10 + 24)`, and re-run `callB`, `storesB`, `midB`, `total` and `preB_lower`/`within`.
- **Items 2 and 3.** As scoped in R2-2.

### D1. The finding: a `pair` bound by the heap used compounds over 26 cells (`kT_big`, `preB_false`)

- **What.** B1e batches 10 and 11 bound `pair`'s charge at a call (`PairB.pairBudget`, `g24` of both capacities) by `pb d = 6 d + 446`, `d` the heap used since the `Flushes` started (`FlushesSetB.pair_le`, `pair_le_base`; here `pair_leK` from `KInv`). The charge is itself counted in the heap used, so a call at heap `d` ends at most at `7 d + c`. With 2 to 4 charging calls (190, 188, 189, 191) that is a factor of at most `7 ^ 4`, harmless. `flushes_keccak` charges at 26 cells, so the bound is at least `7 ^ 26` times the heap used before the loops (`loopT_ge`: `7 ^ k * D ≤ loopT D j k`; `kT_big : 2 ^ 64 < kT bc`). So `Fits env (fun _ _ => kT bcK)` holds at no state, and `FlushesKeccakB.preB_false : ¬ PreB env regs m` is proved.
- **Why it is not a weaker statement than intended.** The contract `SpecB` is the one the brief asked for (functional post, no stop, `Fits` of a closed constant). It is true, kernel-checked and vacuous. B1e11's plan and its review (check 4: "quadratic over the loop") assumed the per-cell `pb d_k` grows linearly; with `d_k` itself bounded by the earlier charges it grows geometrically. The contracts as they stand cannot rule this out: `pair`'s post states nothing about capacities, so a `pair` that grew each buffer to its whole charge would triple capacities per call.
- **Why commit it.** The parts are the run a usable contract needs: only the cell's arithmetic (`cellT'`, `fM`, `bM`, `fitBC`, `bndBC`, `ssFitK`) and `pair_leK` read the `pb` bound. With a capacity invariant (below) the per-cell `pair` charge becomes a closed constant and only those lemmas and `IMemF`'s companion change. The vacuity is stated in the module docstrings, the README bullet, the `Table` docstring and the ledger row (`vacuous` in the "yes" column), so no caller can mistake it for a usable contract.
- **What a usable contract needs.** `self`'s capacities bounded by its lengths: `cap ≤ 2 len + 8` for both vectors holds at `Flushes::default()` (`cap = 0`) and is kept by a push (`GrowOneB.GrowOnePostB`'s `CapBound cap (cap + 1) cap'` when `len = cap`, `cap` unchanged otherwise). It needs a second post on `PairB` (each vector's length `+ 1`, the invariant kept), carried through `CountedB`, `MemoryB`, `MemoryIfB`, `BytecodeB` and `StateDerivedB` / `StateStepB`. The lengths at cell `k` of pass `j` are a base `+ 13 j + k` (each cell pushes one entry to each vector), so `pair`'s charge at a cell is linear in `k`, and the whole budget is additive (a few hundred kB).

### D2. The budget (`FlushesKeccakBudB`)

- Before the loops (`preT bc = 3048 + bc + pb 3048`): `state_step` `500` and `pair`'s, `self` empty, so at most `946` (`ssFitK`, `ss_postK`: `pair_leK` at the entry's `KInv` with `NEXT` the entry's); `alloc(288)` `295`; `reserve` `1063` (`rb_eq`: header `(12, B, 0)`, `x11 = 12`, so `(24 + 0 + 12 + 8) * 24 + 7`); twelve `col`s `744`; `bytecode` `bcK` (count `91`, opcode `5`, `bc_eq`) and `pair`'s, at most `pb 3048` (`pair_store`: the length's store at `top - 112` keeps `self`'s words).
- Each cell (`cellT' X a b c = X + (a + b + 70) + c + pb (X + (a + b + 70))`): `llA j k` / `llB j k` (`202 + listBudget` of the list `layout_limb` sums, `limbL_valA`/`limbL_valB` reading the tables' lanes as `limb_valA`/`limb_valB` do), the address `prod`'s `70`, `mR j k` (`memRest j k` for pass `0` and pass `1` cell `0`, `miRest k` otherwise; `mem_eq`, `mi_eq` by `rfl`) and `pair`'s. `loopT` folds the cells, `passT U j k` from the loops' start `U`; `passT_one` (pass `0`'s end is pass `1`'s start), `passT_le`, `passT_ge`.
- No closed sum is compared: parts are generic in `bc` and `U` (tied by `rfl` and `hfit` at the entry), `j`, `k` are variables in the cell lemmas, every arithmetic step is a lemma over atoms (`fA`..`bM`, `fitPre`, `fitBC`, `bndBC`).

### D3. The parts (re-runs of P5's)

- `FlushesKeccakPushB`: `pResB` (`reserve` by `ReserveSpecBW`, sealed `RPreB`/`RPostB`; `res_preB` adds the overflow and `Fits` to `res_pre`, `res_postB` the bound), `push0B`..`push11B` (`col` by `ColAB`, `hret1_19` the bound, `hret1_20` the code; `push_okB` = `push_okF` and `cp3`'s stores keeping `NEXT`). Invariant `PContB`: `NEXT ≤ NEXT₀ + (2304 + 62 k)`.
- `FlushesKeccakBcB`: `pBCB` (`bytecode` by `BCPreB`/`BCPostB`, `bcPreB_of`; tables by `cellLanesW` through `HoldsT.exists_ghost` (`CLPreB`, `CLPostB`, the tables `Placed` on the stack); `arr_next`). Continuation `OContB` with `NEXT ≤ NEXT₀ + preT bc`.
- `FlushesKeccakBodyB`: `pOB` (copy of `pOF`, `onext2`: the two stores keep `NEXT`), `pB1B`, `pB2B` (`layout_limb` by `LLPreB`/`LLPostB`; `cpv_next`), `pB3B` (copy of `pB3F`, no call, no store; the bound passes unchanged).
- `FlushesKeccakStepB`: `pMIB`, `pMB` (`prod` by `ProdAB`, then `memory_if` / `memory` at the cell's values, sealed `MIPreB`/`MIPostB`/`MPreB`/`MPostB`; `imem_pair` = `pair_leK` at `IMemF`'s `KInv`). `NContB` carries `NEXT ≤ NEXT₀ + passT U j (k + 1)`.
- `FlushesKeccakB`: `pTB` (copy of `pTF`), `innerB`, `outerB` (`Total.loop` as P5's, the bound in the measure's invariant), the return by `FlushesKeccakF.finF` unchanged (the post is P5's `PostF`), `totalB` (`state_step` by `SSPreB`/`SSPostB`, `alloc` by `AllocW`, its null branch closed by the executor from `alloc`'s result at least `NEXT`).

## New `Pre` conjuncts: which call-site fact discharges each

`python3 campaign/scripts/sites2.py flushesKeccak`: one site, `Verifier/Layout/Tables` 9 (`x10 = sp + 0x20`). `PreB = PreT ∧ Fits (kT bcK)`. `PreT` is `FlushesSetT.PreT`, discharged in `TablesT` already. `Fits` cannot be discharged anywhere (`preB_false`). For the callees: every `Fits` inside the parts is discharged from `hfit` and the carried bound (kernel-checked); `ReservePreB`'s overflow conjunct by `rb_eq` (`1056 < 2 ^ 63`), `PreBP`'s `Placed` by the tables' stack addresses (`cl_preB_at`).

## New `Post` conjuncts: which caller uses each

No new functional post (P5's `PostF`). `flushesKeccakW` (`…WE`) adds `NEXT' ≤ NEXT + kT bcK`, for `tables` (175), which cannot use it while it is vacuous. Inside: `BoolB1e7.stateStepW` (through `FlushesSetB.ssB_lower`), `BoolB1a.allocW`, `BoolB1a.reserveFormW`, `BoolB1e.colW` (through `colBF_lower`, `colAB_of`), `BoolB1e9.bytecodeW`, `BoolB1e5.cellLanesW`, `BoolB1e6.layoutLimbW`, `BoolB1e.prodW` (through `prodSBF_lower`, `prodAB_of`), `BoolB1e9.memoryIfW`, `BoolB1e8.memoryW`.

## Evidence

From `formal/rv64mc`, `LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots`:

```
timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.FlushesKeccakBudB \
  Rv64mc.Proof.Layout.FlushesKeccakPushB Rv64mc.Proof.Layout.FlushesKeccakBcB Rv64mc.Proof.Layout.FlushesKeccakBodyB \
  Rv64mc.Proof.Layout.FlushesKeccakStepB Rv64mc.Proof.Layout.FlushesKeccakB Rv64mc.Table.BoolB1e12 > build187.log
-> rc=0, Build completed successfully (6492 jobs).   (before 683f88dfd)
   FlushesKeccakBudB 1.0 s, PushB 12 s, BcB 4.2 s, BodyB 11 s, StepB 2.7 s, FlushesKeccakB 4.9 s, BoolB1e12 1.6 s
same command > build187b.log -> rc=0, Build completed successfully (6492 jobs).   (before 2c9935d5c)
lake build Rv64mc.Proof.Layout.FlushesKeccakB Rv64mc.Table.BoolB1e12 > build187c.log -> rc=0   (before 632f28b38)
```

- Warnings: 4 in each log, the existing `Proof/Field/Reverse.lean` and `ESumBlockT.lean` module-system notes; none from the new modules (`lean-check.sh`, warnings as errors, no message on each new file).
- The first build of `2c9935d5c` failed on `preB_false` (an un-beta-reduced `Fits`) and its `#guard_msgs` pin reported `sorryAx`; fixed before the commit. That pin is what shows the vacuity lemma closed.
- No `maxHeartbeats`, `maxRecDepth`, `sorry`, `native_decide`, `bv_decide`, `implemented_by` or `axiom` in the new files (grep empty); no line over 120 characters (Python `len`); no U+2013 or U+2014.
- Docs: `README.md` (`Proof/` bullet, `Table/` list `BoolB1e12`), `notes/total-status.md` one row appended at the end ("No-abort contracts"), marked `vacuous`. `git status` clean.

## Not done (both rounds)

- **The capacity fix and a non-vacuous 187** (R2-2). The ledger row stays `vacuous`.

- **175 `tables`**: its budget is the sum of its callees' and contains `kT bcK` (> `2 ^ 64`), so its no-abort contract would be vacuous as well. Not started; it waits on a usable 187 (D1's capacity invariant).
- **45 `build_layout`**: plan only (below); it waits on 175.

## Plan

### Fix 187 first (D1)

1. `PairB`: a second contract with `CapOk M a := cap ≤ 2 len + 8` for both vectors in pre and post, and each length `+ 1` (from `GrowOnePostB`'s `CapBound` when `len = cap`).
2. Carry `CapOk` (pre to post) through `CountedB`, `MemoryB`, `MemoryIfB`, `BytecodeB`, `StateDerivedB`, `StateStepB` as second contracts (posts are conjunctions, so the existing ones are mono-images).
3. In 187: add `CapOk` at `self` to `PMemF`/`OMemF`/`IMemF`'s companions (`KInv` already holds `FlushesFormT`); replace `pair_leK` by `pair ≤ pc (len)` with `len` from `FlushesIn` (`flC j k`'s lists: a base plus `13 j + k`), and `cellT'`'s `pb (…)` by that closed `pc j k`. The parts change only at `pMIB`/`pMB`/`pBCB`/`totalB`'s `pair` steps.

### `tables` 175 (after 187)

- Calls in order (`sites2.py`): `flushes_keccak` (9), `from_elem` (14, `n = 92`), `memset` (25, `200` bytes at `sp + 0x50`), `keccak_f` (28), `memcpy`, `alloc(480)` (57), `flushes_arith` (64, opcode `0`), `from_elem` (69, `13`), `flushes_arith` (87, opcode `1`), `from_elem` (92, `13`), `flushes_set` (107), `from_elem` (112, `7`), `flushes_deref` (127), `from_elem` (132, `14`), `flushes_jump` (147), `from_elem` (152, `14`), the copies (`memcpy`).
- Budget, a closed sum over atoms: `kT' bcK` (the fixed 187) `+ (64·92 + 160) + 487 + arT (bcA 0#64) + (64·13 + 160) + arT (bcA 1#64) + (64·13 + 160) + setB bcR mcR + (64·7 + 160) + DT (dJ cD sD) + (64·14 + 160) + JT (jJ aN1 aN2 aF1 aF2) + (64·14 + 160)`. No `pair` term: each builder makes its own `Flushes`.
- Missing leaf contracts: `memset` and `keccak_f` keeping `NEXT` (`HoldsT.within` with budget `0` over a precondition with the destination `Placed` on the stack, as `KeccakCellLanesB.PreBP` / `BoolB1e5.cellLanesW`); `memcpy` has `BoolB1a.memcpyN`; `from_elem` has `FromElemB` (`feBudget = 64 n + 160`, `n = x12`), `alloc` `AllocW`, the builders their `…W`.
- Parts: `TablesT`'s `total` entry run (six calls to labels 94/111), `Rounds.p55`..`p145`, `Tail.p165`/`p184`, `Loop.loop`, each carrying `NEXT ≤ NEXT₀ + (prefix sum)`; the five `flushes_*` `Fits` (sites 64, 87, 107, 127, 147) from that bound; the builders' posts imply `TablesT`'s `BPost` (`PostF → PostT`).

### `build_layout` 45 (after 175)

As B1e11's plan: callees 175, 181, 186, 182, 150, `keccak_shape`, `count_columns`, allocation; budget a function of the announced sizes through `column_kappas`' `47 + t (3680 t + 4157)` (`t = 6`), `stacked_blocks`' and `stack`'s at the placements' count, `bus_layout`'s, and `tables`'; both loops' invariants (`OuterStmt` over the six tables, the inner over count columns) carry `NEXT` with a bound linear in the passes done, as `ColumnKappasB`'s `XB`.

## Where to look hardest

1. `FlushesKeccakBudB.kT_big` and `FlushesKeccakB.preB_false`: that the contract is vacuous, and that the D1 diagnosis (the `pb` bound compounds) is the cause, not a slack constant. `loopT_ge` uses only `cell_ge7 : 7 X ≤ cellT' X a b c`.
2. Whether the same compounding threatens a non-vacuous earlier contract: 190, 188, 189, 191 charge `pair` at 2 to 4 calls, a factor at most `7 ^ 4`; their budgets stay well below the heap, but a reviewer may want them bounded numerically.
3. `FlushesKeccakPushB.rb_eq`: `reserve`'s budget read on the stored header (cap `12`, len `0`, `x11 = 12`).
4. `FlushesKeccakBcB.pair_store` and `pBCB`'s `bytecode` `Fits` (`bc_eq` at `x11 = 91`, `x12 = 5`).
5. `FlushesKeccakStepB.pMIB`/`pMB`: `e1` (`passT U j (k + 1)` as `cellT'` with `mR` rewritten by `mR_mi` / `mR_mem`) and `NB` across `last_k`.

# Batch 13: the capacity fix (items 1 and 2 done; item 3 not started)

- Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-boolb-b1e12`.
- Base `d1aa0e473`. Head `c53770106`.
- Commits:
  - `13447dd26` feat(formal): rv64mc's pair with no abort and its capacity steps
  - `c53770106` feat(formal): rv64mc's counted, memory and memory_if with their capacity steps

## Summary

| # | function | what | where |
| --- | --- | --- | --- |
| 200 | `pair` | `PairB.SpecB` with the post `PostC = PostT ∧ CapStep (x10) ∧ CapStep (x10 + 24)` | `Proof/Layout/PairCapB` (`finC`, `callC`, `storesC`, `midC`, `totalC`, `withinC`); `Table/BoolB1e13.pairC`, `pairCW` |
| 198 | `counted` | `CountedB.SpecB` with `CapSteps m m' (x10)` added | `Proof/Layout/CountedCapB` (`pfC_of`, `pairBFC_lower`, `finC`, `totalC`, `withinC`, `CapStep.of_eq`, `CapStep.bound`, `capSteps_keep`); `BoolB1e13.countedC`, `countedCW` |
| 197 | `memory` | `MemoryB.SpecB` with `CapSteps` | `Proof/Layout/MemoryCapB` (`memoryC`, `withinMC`); `BoolB1e13.memoryC`, `memoryCW` |
| 210 | `memory_if` | `MemoryIfB.SpecB` with `CapSteps` | `Proof/Layout/MemoryIfCapB` (`memoryIfC`, `withinIC`); `BoolB1e13.memoryIfC`, `memoryIfCW` |
| 187 | `flushes_keccak` | item 3 not done; ledger row stays `vacuous` | plan below |

Pins `[propext, Classical.choice, Quot.sound]`: `PairCapB.totalC`, `CountedCapB.totalC`, `MemoryCapB.memoryC`, `MemoryIfCapB.memoryIfC`, the eight `BoolB1e13` theorems.

## D1. The post: `CapStep`, not `cap ≤ C + 2 len + 8`

- **What.** `CapStep m m' v := vecCap m' v = vecCap m v ∨ (vecLen m v = vecCap m v ∧ CapBound cap (cap + 1) (vecCap m' v))` (`PairCapB`). `CountedCapB.CapSteps m m' a` is the step for both vectors at `a` and `a + 24`. Every new contract's post is its `B` contract's post `∧ CapSteps m m' (regs .x10)`; its precondition is the `B` contract's, unchanged.
- **Why.** The step needs no constant `C` and no length hypothesis. A caller that holds `cap ≤ C + 2 len + 8` keeps it with `CountedCapB.CapStep.bound` (the step, and the length `+ 1` from the functional post). So a robustness form (`FR`, track P5) can sit beside these contracts: each is self-contained and states one more conjunct.
- **Claims.** `CapBound cap (cap + 1) c'` is `c' ≤ 2 cap ∨ c' ≤ cap + 1 ∨ c' ≤ 8`, so with `len = cap`, `c' ≤ 2 len + 8`. That is the whole of `CapStep.bound` (6 lines).

## D2. `PairCapB`: `CapI` as an extra hypothesis, not copied invariants

- **What.** R3 planned copies of `MInv`, `SInv1`, `SInv60` and `SInv2` with the fresh disjunct strengthened. I left the invariants as they are. Each part instead takes `CapI m M c l` (the capacity word at `c` the entry's, or `m`'s vector full and the word within `CapBound`) as an extra argument: push's from 30 to 86, and pull's too at 86. `finC` turns them into the two `CapStep`s through `r0`/`r24` and `vecCap_eq`/`vecLen_eq`/`add24_16`.
- **Why.** The existing invariants stay positional (`hI_k` numbering unchanged), so the five proofs are `PairB`'s and `PairT.fin`'s with these changes only:
  - three `hq1.keep r0` / `k0` (no store hits a capacity word);
  - `Or.inl s0` and `Or.inl hI_20` on the room branches;
  - `CapI.grown (by omega) hret1_23` on the two full branches (`hret1_23`, `GrowOnePostB`'s `CapBound`, after `rvCapAt_eq` with `s0` or `hI_20`; `omega` reads `len = cap` from the branch's `hc'`).
  `CapI` is a plain `def`, so no `omega` call splits on it.
- **Evidence.** `lean-check.sh PairCapB.lean`: no message, 18 s, 4.3 GB.

## D3. `counted`, `memory`, `memory_if`: only the parts that see the post re-run

- **`counted`.** `CountedB.midB` is reused unchanged: its continuation `hfin` is abstract. `finC` and `totalC` are `finB` and `total` with:
  - `pair`'s post `PPostFC` (sealed: `PPostF ∧ CapSteps`);
  - the final post `⟨⟨hPo _, flushes⟩, hks _ (pPostFC_caps hret1_16 rfl)⟩`.
  `capSteps_keep` moves the steps from the call's memory `M` to the entry's `m`: `self`'s words at `+0`, `+16`, `+24`, `+40` are kept above the stack top (`ConcatFormT.keepM`, as `pair_fits` does for `+0`, `+24`). It takes `FlushesT env m (regs .x2) (regs .x10)`, the first conjunct of both `CountedT.PreT` and `MemoryT.PreT`/`MemoryIfT.PreT`.
- **`pair` at `counted`'s call.** `pfC_of` is `StateDerivedB.pfB_of` with the steps carried. `pairBFC_lower` is `CountedB.pairBF_lower` with them carried through `HoldsT.of_holds_lower`.
- **`memory`, `memory_if`.** `memoryC` and `memoryIfC` are `MemoryB.total` and `MemoryIfB.total`, with `counted`'s post sealed as `KPostBC` (`kPostBC_B` gives the old `KPostB`, `kPostBC_caps` the steps). The last goal adds the steps by `capSteps_keep hP.1 hpre_2 (by omega) F2` (`chain_frame F6 hlim` for `memory_if`), the frame to `counted`'s call that `mem_fits`/`mi_fits` already use.
- **`Table`.** At `e₀.lowerHeap h` with `BoolB1e8`'s hypotheses: `countedC` over `pairBFC_lower (pfC_of (pairC _ hnext)) FlushesT6e.pairForm LayoutP8P5b.pairF`, `memoryC`/`memoryIfC` over `countedCW`.

## New `Pre` conjuncts

None: every new contract's precondition is its `B` contract's (`PairB.PreB`, `CountedB.PreB`, `MemoryB.PreB`, `MemoryIfB.PreB`), so `preB_lower` and `within` are reused. Sites (`sites2.py`): `pair` at `counted` 53 and `state_derived` 72; `counted` at `bytecode` 100 and `memory` 33 (and `memory_if`); `memory` at `memory_cols` 75 and `flushes_arith` 239; `memory_if` at `flushes_keccak` 251. They discharge the same `PreB`s as before.

## New `Post` conjuncts: which caller uses each

- `pair`'s `CapStep`s: used by `CountedCapB.finC` (through `PFC`, `PPostFC`).
- `counted`'s `CapSteps`: used by `MemoryCapB.memoryC` and `MemoryIfCapB.memoryIfC` (through `KPostBC`).
- `memory`'s and `memory_if`'s `CapSteps`: for 187's cells (item 3, not done). No caller uses them yet.

## Budgets below the heap

The four budgets are the `B` contracts' (`pairBudget`, `cntBudget`, `memBudget`, `miBudget`). Each reads the entry's capacities, so none is a closed constant. Each is satisfiable at a small `self` (`pairBudget = 2 (9 · 24 + 7) = 446` at capacities `0`), and is bounded at its caller's `Fits`. The capacity steps exist so that 187's `Fits` can be a closed additive constant (item 3). No new closed budget was introduced, so `BoolB1eFits` is unchanged.

## Evidence

From `formal/rv64mc`, `LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots`; logs in `.../scratchpad/runW8b1e13/`:

```
timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.PairCapB Rv64mc.Table.BoolB1e13 > b1b.log
-> rc=0, Build completed successfully (6258 jobs).   (before 13447dd26)
timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.CountedCapB \
  Rv64mc.Proof.Layout.MemoryCapB Rv64mc.Proof.Layout.MemoryIfCapB Rv64mc.Table.BoolB1e13 > b4.log
-> rc=0, Build completed successfully (6378 jobs).   (before c53770106)
```

- Warnings: only the existing `Proof/Field/Reverse.lean` and `ESumBlockT.lean` module-system notes. `lean-check.sh` (warnings as errors) reports no message on each new file.
- No `sorry`, `native_decide`, `bv_decide`, `implemented_by`, `axiom` or `maxHeartbeats` in the new files. No line over 120 characters (Python `len`). No U+2013 or U+2014.
- Docs: README `Proof/` bullet (after `FlushesKeccakStepB`) and `Table/` list (`BoolB1e13`). Four rows were appended to "No-abort contracts" in `notes/total-status.md`, after 187's row.

## Not done: item 3 (187 additive), exactly where I stopped

Nothing of item 3 was written. The branch is clean at `c53770106`. Item 3 needs a capacity invariant carried through 187's B parts, because `IMemF`/`OMemF` hold no capacity fact (`SelfIn`'s `FlIn` pins `self`'s header to a ghost `M0` but not the capacity's value) and are existing statements. Resume plan:

1. **Invariant.** Define `CapOk M a C := cap(a) ≤ C + 2 len(a) + 8 ∧ cap(a + 24) ≤ C + 2 len(a + 24) + 8`, with `a = top - 1200` (`top + 18446744073709550416#64`). Use `IMemC := IMemF ∧ CapOk` and `OMemC := OMemF ∧ CapOk`; the lengths at cell `(j, k)` are `(flC j k).push.length` and `.pull.length` through `SelfIn`/`FlIn`/`FlushesIn`.
2. **Entry of the loops** (after `bytecode`, `OContB`): `CapOk` with `C = preT bc / 24`, from `KInv` by `FlushesKeccakBudB.cap_leK` (`24 cap ≤ NEXT - NEXT₀ ≤ preT bc`).
3. **Steps that keep `self`'s 48 bytes.** Calls: `IMem.call`'s second conjunct (words in `[top - 1248, top - 1152)` kept; `self` is `[top - 1200, top - 1152)`). Stores: `get_ne`, as `IMemF.store`. The `cpv` copies are at `top - 224` and up. Copy `FlushesKeccakBodyB.pB1B`, `pB2B`, `pB3B`, `MContB`, and `FlushesKeccakStepB.NContB`, `pMIB`, `pMB` with `CapOk` in their continuations.
4. **The step.** `pMIB`/`pMB` take `memoryIfCW`/`memoryCW` (`BoolB1e13`) sealed as `MIPostB`/`MPostB` plus `CapSteps`. `CapStep.bound` with `IMemF.flush`'s lengths (`flC j (k + 1)`, one longer each) gives `CapOk` at `k + 1`. `imem_pair` becomes `pairBudget ≤ pc j k := 2 ((3 (C + 2 Lmax + 8) + 9) 24 + 7)`, `Lmax` the longer length, a closed function of `j`, `k`.
5. **Budget** (`FlushesKeccakBudB` copy): `cellC X j k := X + (llA + llB + 70) + mR j k + pc j k` is additive, so `kTC bc` is a closed sum. Prove `kTC bcK < 2 ^ 30` in `Table/BoolB1eFits` by `decide +kernel` (with `heap_room`), as `setFits`. Mind the closed-sum pitfall: lemmas over atoms in the parts, the closed value only in the `Fits` file.
6. **Loop and top.** Re-run `FlushesKeccakB.innerB`, `outerB` (the measure's invariant with `CapOk`), `totalB`, `preB_lower` and `within` with `kTC`. Then add new `Table` theorems and remove the ledger's `vacuous` mark on a new 187 row; the old row describes the old, vacuous contract.

## Where to look hardest

1. `PairCapB.callC`/`totalC`: that `hret1_23` is `GrowOnePostB`'s `CapBound` (and not the heap bound `hret1_24`). It typechecks against `CapI.grown`'s argument, whose type is a `CapBound`, so a wrong index would not compile.
2. `CountedCapB.capSteps_keep`: `self` lies above the stack top at the entry (`StackObj`), so `keepM`'s `.inr` case applies to all four header words.
3. That the four new contracts' preconditions are literally the `B` ones (`PreB`), so no call site changes.

# Batch 14: `flushes_keccak` (187) non-vacuous (batch 13's item 3)

- Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-boolb-b1e12`.
- Base `c53770106`. Head `7626beb90`.
- Commit: `7626beb90` feat(formal): rv64mc's flushes_keccak with no abort under an additive budget

## Summary

| # | function | what | where |
| --- | --- | --- | --- |
| 187 | `flushes_keccak` | P5's `FlushesKeccakF.SpecF` with no stop under `Fits` of the closed additive `kTC bcK`; **not vacuous**: `kTC bcK < 2 ^ 30` | `Proof/Layout/FlushesKeccakC` (`PreC`, `SpecC`, `pTC`, `innerC`, `outerC`, `totalC`, `preC_lower`, `withinC`), parts `FlushesKeccakBudC`, `FlushesKeccakPushC`, `FlushesKeccakBcC`, `FlushesKeccakBodyC`, `FlushesKeccakStepC`; `Table/BoolB1e14.flushesKeccakC`, `flushesKeccakCW`, `flushesKeccakCE`, `flushesKeccakCWE`; `Table/BoolB1eFits.keccakFits` |

Pins `[propext, Classical.choice, Quot.sound]`: `FlushesKeccakC.totalC`, `withinC`, the four `BoolB1e14` theorems, `BoolB1eFits.keccakFits`. No existing statement changed: the old `FlushesKeccakB.SpecB`, `kT`, the `BoolB1e12` theorems and the ledger row marked `vacuous` stay as they were. `BoolB1eFits` gained one theorem, one import and its docstring's sentence on 187.

## D1. The invariant: `CapOk top C M`, memory lengths, beside `OMemF`/`IMemF`

- **What.** `FlushesKeccakBudC.CapOk top C M := cap(a) ≤ C + 2 len(a) + 8 ∧ cap(a + 24) ≤ C + 2 len(a + 24) + 8`, `a = top + 18446744073709550416#64` (`top - 1200`), cap and len read from `M` (`vecCap`, `vecLen`). Every continuation of the copied parts takes `CapOk top C M` right after `IMemF`/`OMemF` (`B1ContC`, `B2ContC`, `MContC`, `NContC`, `pOC`'s `hin`, `pTC`'s `h439`, `innerC`'s and `outerC`'s measure invariants). `C` is a variable of every part; it is `preT bcK / 24` only in `totalC`.
- **Why memory lengths and not `j, k`.** `CapOk` then does not change across a cell or a pass (`IMemF` at `k = 13` to `OMemF` at pass `1`, `pTC`; `OMemF` to `IMemF` at cell `0`, `pOC`), and depends only on `self`'s four words at `+0`, `+16`, `+24`, `+40`, so one lemma keeps it (`CapOk.congr`, agreement on `[top - 1200, top - 1152)`). Lengths enter only at the step (`capOk_step`) and the charge (`pair_leC`), through `SelfIn.get`'s `FlushesIn` (`vecLen = (flC j k).push.length`) and `flC_len`.
- **Kept by** (each a two-line lemma): calls whose writes lie in `[top - 224, top - 104)` (`capOk_call`, from `IMem.call`'s keep of `[top - 1248, top - 1152)`: `layout_limb` twice, `prod`); the copy into `values` (`capOk_cpv`, stores at `top - 224` to `top - 184`); the outer prefix's two stores at `top - 1216`, `top - 1208` (`capOk_o2`); `pB3C` and `pTC` store nothing (the executor passes `M` unchanged, `hC trivial`).

## D2. Entry and step

- **Entry** (`totalC`, in the `OContB` continuation): `capOk_ofK hK hN` with `hK` the `KInv` inside `OMemF` (`hO.1.1.2`) and `hN : NEXT M ≤ NEXT m + preT bcK`. `KInv`'s `Lo` says each buffer is empty or allocated since the entry, its footprint below `N ≤ NEXT`, so `24 cap ≤ NEXT M - NEXT m ≤ preT bcK` (`FlushesKeccakBudB.cap_leK`, as `pair_leK` reads it), hence `cap ≤ preT bcK / 24`. `OContB` itself (batch 12) is reused unchanged: its bound is `preT`, not `kT`.
- **Step** (`pMIC`, `pMC`): after `prod`, `C1 := capOk_call …` at the call memory; `memory`'s / `memory_if`'s post sealed as `MPostC` / `MIPostC` (`PostMC` / `PostIC` with the heap bound) gives `CapSteps M1 m2 (top - 1200)` (`m_postC`, `mi_postC`, `r10 = rfl`). `capOk_step` is `CapStep.bound` for both vectors with `vecLen m2 = vecLen M1 + 1` from `I1`'s and `I2`'s `FlushesIn` and `cellF_len` (each cell is one `counted`, one `pair`: one entry pushed to each vector).
- **Charge.** `pair_leC : pairBudget R M1 ≤ pc C j k` from `C1` and the lengths `lenK j k = 2 + 13 j + k` (`flC_len`; `flB` has `2`, by `rfl`). `pc C j k = 2 ((3 (C + 2 lenK j k + 8) + 9) 24 + 7)`, closed in `C`, `j`, `k`.

## D3. The budget and the copies

- `cellC' X a b c q = X + (a + b + 70) + c + q` (linear: no compounding), `cellC C X j k` with `q = pc C j k`; `loopC`, `startC`, `passC` and their lemmas are `loopT`'s etc. with `C` threaded. `kTC bc = passC (preT bc / 24) (preT bc) 1 13`. `fA'`, `fB'`, `fP'`, `fM'`, `bM'` are `fA`.. over `cellC'`, with `hp : p ≤ q` in place of the `pb` bound. `fitPreC`, `fitBCC` are `fitPre`, `fitBC` over `kTC` (`passC_ge`, `generalize` before `omega`).
- **Why the pushes and `bytecode` are copied (`FlushesKeccakPushC`, `FlushesKeccakBcC`).** `pResB`, `push0B`..`push11B`, `pBCB` take `hfit : NEXT m + kT bc ≤ heapEnd`, which no state satisfies. Each reads it once for its call's `Fits` (then `clear hfit`), so the copies are textual: `kT bc` to `kTC bc`, `fitPre` to `fitPreC`, `fitBC` to `fitBCC`; their invariants (`PContB`, `RPreB`, `OContB`, …) are reused from the `B` modules. Not in the brief's list; necessary.
- **One fix-up in `StepC`.** The last-cell-but-not-13 branch's `omega` (`exact hc (by congr 1; omega)`) hit maximum recursion once `C1`, `CS`, `C2` and the address fact `a152` were in context; `clear C2 CS C1 a152` before it (PROVING.md's pitfall). No heartbeat or recursion-depth option is raised anywhere.

## New `Pre` conjuncts

`PreC = PreT ∧ Fits (kTC bcK)`. Site (`sites2.py flushesKeccak`): `Verifier/Layout/Tables` 9 (`x10 = sp + 0x20`). `PreT` is discharged in `TablesT` already; `Fits (kTC bcK)` is for `tables` (175)'s no-abort proof (not done), whose budget will contain `kTC bcK` in place of `kT bcK`. Callees: `memoryCW` / `memoryIfCW` have the `B` preconditions (`MemoryB.PreB`, `MemoryIfB.PreB`), so `MPreB` / `MIPreB` and their discharge (`m_preB_of`, `mi_preB_of`) are unchanged; the `Fits` inside the parts come from `hfit` and the carried bound.

## New `Post` conjuncts

None new in the functional post (`PostF`). `withinC` (`flushesKeccakCW`, `…CWE`) adds `NEXT' ≤ NEXT + kTC bcK`, for `tables` (175). Inside, the capacity steps of `memory` / `memory_if` (batch 13's posts that had no user) are now used by `capOk_step`.

## Budget below the heap

`BoolB1eFits.keccakFits : kTC bcK < 2 ^ 30` by `decide +kernel` (no tactic unfolds the sum); with `heap_room : 2 ^ 30 < 0x78000000 - heapStart.toNat`, `PreC`'s `Fits` holds at `NEXT = heapStart`. Value `6101262` by `#eval` in a scratch file (not committed; `preT bcK = 36320`). It will be part of `tables`' (175) `Fits` at its call of 187, and through it `build_layout`'s.

## Evidence

From `formal/rv64mc`, `LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots`; logs in `.../scratchpad/runW8b1e14/`:

```
timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.FlushesKeccakBudC \
  Rv64mc.Proof.Layout.FlushesKeccakPushC Rv64mc.Proof.Layout.FlushesKeccakBcC Rv64mc.Proof.Layout.FlushesKeccakBodyC \
  Rv64mc.Proof.Layout.FlushesKeccakStepC Rv64mc.Proof.Layout.FlushesKeccakC Rv64mc.Table.BoolB1e14 \
  Rv64mc.Table.BoolB1eFits > b4.log
-> rc=0, Build completed successfully (6528 jobs).   (before 7626beb90)
```

- Module times (earlier builds b0 to b3 of the same files): `FlushesKeccakBudC` 1.8 s, `BodyC` 11 s, `PushC` 9.3 s, `FlushesKeccakC` 4.5 s, `BoolB1e14` 1.5 s, `BoolB1eFits` 1.9 s; `lean-check.sh` `StepC` 3.6 s, `BcC` 4.3 s; peak resident at most 5.7 GB.
- Warnings: only the existing `Proof/Field/Reverse.lean` and `ESumBlockT.lean` module-system notes. `lean-check.sh` (warnings as errors) reports no message on each new file.
- No `sorry`, `admit`, `native_decide`, `bv_decide`, `implemented_by`, `axiom` or `maxHeartbeats` in the new files; no line over 120 characters (Python `len`); no U+2013 or U+2014 in the new files or the added doc text.
- Docs: README `Proof/` bullet (after `MemoryIfCapB`) and `Table/` list (`BoolB1e14`); `notes/total-status.md` one row (`flushes_keccak` (additive), `yes`) as the last row of the "No-abort contracts" table, before the notes that follow it (line 507). The old 187 row stays `vacuous`.

## Not done

- `tables` (175) and `build_layout` (45) no-abort: not started (the plan in batch 12's defence holds with `kTC bcK` for `kT' bcK`).
- `notes/total-status.md`: about 75 no-abort rows from earlier batches (mine of batches 12 and 13 among them) sit after the table's notes (from line 527), where they do not render as part of the table. I left them; the merge may want to move them up.

## Where to look hardest

1. `FlushesKeccakBudC.CapOk.congr`: that the four words it rewrites (`a`, `a + 16`, `a + 24`, `a + 40`) are all in `[top - 1200, top - 1152)`, and `capOk_ofK`: `C = D / 24` from `cap_leK` on both vectors.
2. `FlushesKeccakStepC.pMIC` / `pMC`: `C1` is taken at the memory after `prod` (the memory `memory` / `memory_if` is called with), so `pair_leC`'s `pairBudget R M1` is the budget the callee charges, and `CS` is about that same `M1`.
3. `flC_len` for pass `1`: `flS 1 = flC 0 13` gives `lenK 0 13 = 15 = lenK 1 0`.
4. `totalC`: `outerC`'s `hfit` is `hfit : NEXT m + kTC bcK ≤ heapEnd` by `kTC`'s definition (`passC (preT bcK / 24) (preT bcK) 1 13`), with `C = preT bcK / 24` matching `capOk_ofK`'s.

## Coordinator note (review R1 of batches 12 to 14)

Clean. The ledger rows of batches 12 and 13 were moved into the table at merge. Open nits: the declaration docstrings of `FlushesKeccakB.PreB`, `SpecB`, `totalB`, `within` and the four `BoolB1e12` theorems say "never aborts" without noting the contract is vacuous (the module docstrings, README and ledger do); `heap_room` writes `0x78000000` for `heapEnd`; `PushC`/`BcC` duplicate about 610 lines of `PushB`/`BcB`.

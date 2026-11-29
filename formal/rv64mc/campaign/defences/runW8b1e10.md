# Defence: wave 8, track B1e (MainSpecB: layout), batch 10

- Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b1e10`.
- Base `b5a804c36`. Head `1c81e90eb`.
- Commits:
  - `8e67cd272` feat(formal): rv64mc's flushes_set with no abort, a constant budget
  - `1c81e90eb` feat(formal): rv64mc's flushes_jump with no abort, a constant budget

Paths are relative to `formal/rv64mc/`.

## Summary

| # | function | what | where |
| --- | --- | --- | --- |
| 189 | `flushes_set` | P5's `FlushesSetF.SpecF` with no stop, under `Fits` of the constant `setB bcR mcR` | `Proof/Layout/FlushesSetB` (`pb`, `bcR`, `mcR`, `s5`, `setB`, `PreB`, `SpecB`, `cap_le`, `pair_le`, `bc_eq`, `mc_eq`, `ProdAB`, `SSPreB`/`SSPostB`, `BCPreB`/`BCPostB`, `MCPreB`/`MCPostB`, `p84B`, `p44B`, `p19B`, `totalB`, `ssB_lower`, `mcB_lower`, `preB_lower`, `within`); `Table/BoolB1e10.flushesSetB`, `flushesSetW`, `flushesSetBE`, `flushesSetWE` |
| 191 | `flushes_jump` | P5's `FlushesJumpF.SpecF` with no stop, under `Fits` of the constant `JT (jJ aN1 aN2 aF1 aF2)` | `Proof/Layout/FlushesJumpTailB` (`bcRest`, `mcRest`, `step`, `jTot`, `JT`, `fitX`, `nextX`, `p172B`, `p158B`, `p144B`, `p104B`, `p79B`), `Proof/Layout/FlushesJumpB` (`aN1`..`aF2`, `jJ`, `fitJ`, `bndJ`, `J1B`, `J2B`, `SDPreB`/`SDPostB`, `p41B`, `p70B`, `totalB`, `sdB_lower`, `preB_lower`, `within`); `Table/BoolB1e10.flushesJumpB`, `flushesJumpW`, `flushesJumpBE`, `flushesJumpWE`, `ck8` |
| R9-1 | `BytecodeB.total`'s heartbeat raise | not done | see Not done |
| 190, 188, 187 | `flushes_deref`, `flushes_arith`, `flushes_keccak` | not done | see Not done |

All eight `Table/BoolB1e10` flushes theorems, `FlushesSetB.totalB`/`within`, `FlushesJumpB.totalB`/`within` and `FlushesJumpTailB.p79B` pin `#guard_msgs in #print axioms` at `[propext, Classical.choice, Quot.sound]`; `BoolB1e10.ck8` (a two-line `Nat` fact) pins `[propext, Quot.sound]`. The `Table` theorems come in batch 9's two forms: at every `e₀.lowerHeap h` with `hend` of `e₀`, and at a plain `env` through `Env.raise` (`…E`, under `hlo`).

## Decisions

### D1. The budget is a constant; `pair`'s budget at each call is bounded by the heap used so far (`cap_le`, `pair_le`)

- **What.** `flushes_set` and `flushes_jump` take no input but `sret`, so `Fits` must be of a constant. But `state_step`/`state_derived`, `bytecode` and `memory_cols` each charge `pairBudget regs m`, which reads `self`'s two capacities *at that call*. `self` is the builder's own `Flushes`, from `Flushes::default()`. `FlushesBuildT.FInv env m a N M` (already carried by P5's and the total proofs) says the `Flushes`' footprint, which includes both buffers to their capacity (`FFoot`'s first two disjuncts), lies in `[NEXT at entry, N)` with `N ≤ NEXT M`.
  - `cap_le`: for a `VecT … 24` whose buffer lies in `[NEXT m, N)`, `24 cap ≤ N - NEXT m` (capacity `0`, or the first and last bytes of the buffer are in the footprint; the last byte's word exists since `BufT` puts the buffer below `NEXT`).
  - `pair_le`: hence `pairBudget R M + 6 NEXT(m) ≤ 6 N + 446` (`g24 c = 72 c + 223`). Stated without subtraction because of the toolchain's `omega` bug (see D3).
  - At each such call `N ≤ NEXT M ≤ NEXT(m) + d`, `d` the heap the earlier calls may have used, so `pairBudget ≤ 6 d + 446 = pb d`.
- **Budgets.**
  - 189: `setB bc mc = s5 bc + mc + pb (s5 bc)`, `s5 bc = 1353 + bc + pb 1353 + 70`. `1353 = 500 + 446 + 127 + 280`: `state_step`'s `124 + 376` and `pair`'s at `self` empty (`pb 0 = 446`, FInv's `N = NEXT m` there), `alloc(120)`'s `127`, three `col`s and two `constant`s. Then `bytecode` (`bcR`, its `bcBudget` but for `pairBudget`, at `count = 6`, `opcode = 2`, the five operands) and `pb 1353`, `prod` `70`, `memory_cols` (`mcR`, `mcBudget` but for `pairBudget`, at `addr`, `5`, the static columns) and `pb (s5 bcR)`. `bc_eq` and `mc_eq` split the callees' budgets.
  - 191: head `404 + aN1 + aN2 + aF1 + aF2` (four `prod`s, two `col`s, four `add`s' `asBudget` at the exact Model operands of each `add`: `prod(13,6,0)`/`prod(13,0,1)`, their sum/`col(0,1)`, and the same for `nfp`), `state_derived` `376 + pb 0` (self empty: `empty_of_finv`'s FInv has `N = NEXT m`), `alloc` `127`, builders `280`: `jJ = 1633 + (aN1 + aN2 + aF1 + aF2)` by label 104. Then `jTot j1 bc m1 m2 m3`, one `step d x = d + x + pb d + 70` for `bytecode` and each of the first two `memory_cols` with their `prod`, and `memory_cols` 3 with `pb`. `bcJ = bcRest 11#64 4#64`, `mcC`/`mcD`/`mcF` = `mcRest addrC 8 …`, `addrD 9 …`, `addrF 10 …`.
- **Why not track capacities exactly.** No post states the capacity after `grow_one` (`PairT.PostT` has only `KeptOrFresh`); a capacity-tracking second contract down `pair` → `state_derived` → `counted` → `memory`/`bytecode`/`memory_cols` would redo six executor proofs. The heap-used bound needs nothing new.
- **Claims.** `PreB = PreT ∧ Fits (fun _ _ => budget)`; `PostF` unchanged (P5's). The budget over-approximates (each capacity is charged as if all heap so far were that one buffer), which is sound and a few tens of KB at most.

### D2. Parts as in P5's proofs, `NEXT` carried; the callees' combined contracts built at a lower heap end

- **What.** Every part of `FlushesSetF`/`FlushesJumpF`/`FlushesJumpTailF` is rerun with the callees' no-abort contracts and one extra hypothesis, `NEXT M ≤ NEXT m + d` (or `+ 280 ≤` before the builders), passed to the continuation with the new `d`. `hfit : NEXT m + budget ≤ heapEnd` is a parameter of each part.
- **Callees.**
  - `state_step` (189) and `state_derived` (191): their no-abort contracts give only the total post (`StateStepB`, `StateDerivedB`). `ssB_lower`/`sdB_lower` add P5's value (`StateStepF`/`StateDerivedF`) and the footprint (`…FootT`) at `e₀` through `HoldsT.of_holds_lower`, as batch 9's `cntGB_lower`. Pre raise: `ssPreT_raise`, `sdPreT_raise` (`vecT_raise`, `flushesFormT_raise`, `formT_raise`); `FlushesIn`, `ArgsIn` and the footprint clauses read only `NEXT` (kept by `lowerHeap`), so they pass definitionally.
  - `memory_cols`: `mcB_lower` (`memoryColsW` plus `MemoryColsFootT`'s `Grows`), `mcPreT_raise`.
  - `bytecode`: `bytecodeW`. `col`/`prod`: `ColBF`/`ProdSBF` where P5 used the `self` value (191's head), else `ColAB`/`ProdAB` (`prodAB_of` drops `SelfV`). `constant`: `ConstBF`. `add`: `FormAddGB.SpecGB` (191), its `Fits` given inside the ghost's `Hide` (`⟨_, _, _, _, X _ rfl rfl rfl, fits⟩`), its bound read from the post's `Hide` (`W3.2`, `W5.2`). `alloc`: `AllocW` with `Fits` sealed (`BytecodeB.FitsS`).
- **Executor indices.** The bound conjunct shifts the code equality by one: `hretK_21 → _22` for `ColBF`/`ProdSBF`, `_19 → _20` for `ColAB`/`ProdAB`/`ConstBF`/`AllocW`. `FormAddGB`'s post has `FormAddG`'s shape, so its indices are unchanged.
- **New goals closed.** Each call's `Fits`; in 191's `p70B` the panic after `alloc`'s null result (no `hstop` any more): `hc : r2 x10 = 0` against `AllocPost`'s `NEXT ≤ result` and `next_ge`.
- **Claims.** Every `hstop` parameter of P5's parts is gone; the `Holds…` of each part has no stopping set.

### D3. Closed sums of budgets are never compared by the kernel or `omega`

- **What I found.** `rw [setBudget.eq_1]` on a closed `def setBudget : Nat := s5 + mcR + pb s5` hit "maximum recursion depth", as did `omega` on goals whose atoms are closed budget constants (`bcR`, `mcR`) multiplied by literals. The kernel's `Nat` literal extension evaluates a closed `Nat.add`/`Nat.mul` by `whnf` of its arguments, which unfolds `ccBudget`/`asBudget` of concrete `Form`s.
- **What I did.** Budgets are functions of their atoms (`setB bc mc`, `jTot j1 bc m1 m2 m3`, `jJ a1 a2 a3 a4`, `step d x`), so their equation lemmas are about variables. Every arithmetic step is a lemma over variables (`mc_fit`, `bcPreB_of`, `bc_post`, `fitX`, `nextX`, `fitJ`, `bndJ`, `k0a`..`k1e`, `sdFit`, `alFit`, `at79`, `jt0`..`jts3`), instantiated at the sites; where a lemma body needs `omega` over a closed atom it `generalize`s it first. Facts with closed atoms are hidden as `True → …` during executor runs (the executor's own `omega` otherwise fails silently and leaves its routine goals open, which is how I found it in `p41B`).
- **Where defeq meets exec forms.** The ghosts' `asBudget f os` come in the executor's form (`{terms := [([min (13#64).toNat …], …)]}`); unifying them with `aN1` etc. is by delta of `aN1` and `prodRust`, with `fvar`s on one side, so the kernel never takes the closed-`Nat` path. All builds pass at default heartbeats.

## New `Pre` conjuncts: which call-site fact discharges each

`python3 campaign/scripts/sites2.py flushesSet` and `… flushesJump`: one site each, both in `tables` (175, `Verifier/Layout/Tables` instructions 107 and 147, `sret` at `sp + 0x118` and `sp + 0x330`). Each owes `Fits` of its constant budget at that call: `NEXT` there plus `setB bcR mcR` (resp. `JT (jJ aN1 aN2 aF1 aF2)`) at most `heapEnd`. Not discharged (175 not done); both budgets are closed constants, so `tables`' budget is a sum.

## New `Post` conjuncts: which caller uses each

No new functional post. `flushesSetW`, `flushesJumpW` (and `…WE`) add `NEXT' ≤ NEXT + budget`, for `tables` (175).

Inside the batch: `BoolB1e9.bytecodeW`, `BoolB1e8.memoryColsW`, `BoolB1e7.stateStepW`, `BoolB1e7.stateDerivedW`, `BoolB1e5.formAddW` (through `FormAddGB.specGB_of`), `BoolB1e.colW`/`prodW`/`constantW`, `BoolB1a.allocW` are used.

## Evidence

```
campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.FlushesSetB Rv64mc.Table.BoolB1e10
-> rc=0, Build completed successfully (6402 jobs).   (before 8e67cd272)
campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.FlushesJumpTailB Rv64mc.Proof.Layout.FlushesJumpB Rv64mc.Table.BoolB1e10
-> rc=0, Build completed successfully (6406 jobs).   (before 1c81e90eb)
```

- Warnings: 4 in each log, all the existing `Proof/Field/Reverse.lean` and `ESumBlockT.lean` module-system notes; none from the new modules.
- `lean-check.sh` times, no message: `FlushesSetB` 14 s, 4.6 GB; `FlushesJumpTailB` 12 s, 4.6 GB; `FlushesJumpB` 16 s, 5.2 GB; `Table/BoolB1e10` 2.5 s, 5.3 GB.
- No `maxHeartbeats` option in any new file.
- `grep -n "sorry\|admit\|native_decide\|bv_decide\|implemented_by\|^axiom\|trace_state\|run_tac\|—\|–\|maxHeartbeats"` over the four new files is empty. No line exceeds 120 characters (Python `len`).
- Docs: `README.md` (`Proof/` bullet: `FlushesSetB`, `FlushesJumpB`, `FlushesJumpTailB`; `Table/` list: `BoolB1e10`); `notes/total-status.md` "No-abort contracts" rows for 189 and 191.
- `git status` clean.

## Not done

- **R9-1 (`BytecodeB.total`'s `maxHeartbeats 300000`).** Not cheap: the second executor run (54 to 104) would need its own part lemma stating the state at pc 54 (the registers the run reads and the first run's `A14`..`A20`, `G14`..`G19`, `hP0`, `hl` facts), in `at52B`'s shape. Spent the budget on 189 and 191 instead; the raise stays justified as in batch 9.
- **190 `flushes_deref`, 188 `flushes_arith`.** P5's functional contracts (`FlushesDerefF`, `FlushesArithF`) landed on `formal/rv64mc-safety` at `6de8b8f0d` (P5 batch 10), after this batch's base `b5a804c36`, so their modules are not in this tree; restating them as hypotheses would mean copying their `PostF` definitions and all the part statements. With them merged, each `…B` follows this batch's recipe (`pair_le` for every `pair`-charging call, `step`-style budgets over variables, `ssB_lower`/`sdB_lower`/`mcB_lower` for the footprints).
- **187 `flushes_keccak`.** No functional contract yet (only `FlushesKeccakT`); its loops would also need a budget per iteration.

## Where to look hardest

1. `FlushesSetB.cap_le`/`pair_le`: the last byte `ptr + 24 cap - 1` as a `Word` (needs `hi < 2^64`, from `BufT`'s `Live`), and that `FFoot`'s first two disjuncts are exactly the two buffers; that `FInv`'s `N ≤ NEXT M` is what `p84B`, `p44B` and the tail parts use (`hFN`, `(F1 trivial).2.2.2`).
2. The budget arithmetic: `1353` and `jJ`'s `1633 = 404 + 822 + 127 + 280` against the calls each part makes (`FlushesSetT`, `FlushesJumpT`, `FlushesJumpTailT`); `bc_eq`'s `count = 6`, `opcode = 2` (189) and `bcJ`'s `11`, `4` (191) against `fl1`, `bcV`; `mcR`'s `5` and `mcC`/`mcD`/`mcF`'s `8`, `9`, `10` against the `MCPreB` arguments.
3. `ssB_lower`/`sdB_lower`/`mcB_lower`: the post projections `hq'.1.2`, `hq'.2.2` (resp. `hq'.2`) taken from `e₀`'s side and used at `e₀.lowerHeap h` (definitional through `nextAddr`).
4. `FlushesJumpB.p70B`'s refutation of the panic branch (`hc`, `hret2_16`, `next_ge`), new because `hstop` is gone.
5. `FlushesJumpB.p41B`/`totalB`: each `add`'s `Fits` is supplied for the ghost the executor's `Extra` fixes (`X1`, `X2`); check that `k0c`/`k1c` (`… + c`) unify `c` with the same `asBudget` the post's bound (`W3.2`) charges.

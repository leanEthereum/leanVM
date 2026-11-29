# Defence: wave 8, track B1e (MainSpecB: layout), batch 8

- Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b1e8`.
- Base `baa15a86a`. Head `e0e135728`.
- Commits:
  - `8c675a9d0` feat(formal): rv64mc's Vec<Form>::spec_extend with no abort, budget seBudget
  - `244b9c3e8` feat(formal): rv64mc's <[&[Form]]>::concat with no abort, budget ccBudget
  - `96a4525ce` feat(formal): rv64mc's Flushes::counted with no abort, budget cntBudget
  - `71593cf53` feat(formal): rv64mc's Flushes::memory with no abort, budget memBudget
  - `e0e135728` feat(formal): rv64mc's Flushes::memory_cols with no abort, budget mcBudget

Paths are relative to `formal/rv64mc/`. The brief `taskW8b1e8.md` is on `formal/rv64mc-safety`, not on this branch's base; I read it from the main checkout.

## Summary

| # | function | what | where |
| --- | --- | --- | --- |
| 202 | `Vec<Form>::spec_extend` | P5's `SpecExtendFormF.SpecF` with no stop, under `Fits` of `seBudget fs` | `Proof/Layout/SpecExtendFormB` (`monoB`, `monosB`, `formB`, `formsB`, `rsvB`, `seBudget`, `PreB`, `SpecB`, `FitsS`, `PreBS`, `joinB`, `backB`, `afterB`, `IInvB`, `mono_room`, `innerB`, `OInvB`, `outerB`, `rsv_lt`, `rsv_fits`, `rsv_next`, `total`, `srcFormsT_lower`, `preB_lower`, `within`); `Table/BoolB1e8.specExtendFormB`, `specExtendFormW`, `specExtendFormBE`, `specExtendFormWE` |
| 199 | `<[&[Form]]>::concat` | P5's `ConcatFormF.SpecF` with no stop, under `Fits` of `ccBudget fs0 fs1 fs2` | `Proof/Layout/ConcatFormB` (`rsvC`, `ccBudget`, `PreB`, `SpecB`, `SEPreB`, `SEPostB`, `rsvB_le`, `call_preB`, `call_postB`, `at112B`, `at96B`, `at74B`, `tot_eq`, `fits_tot`, `total`, `sliceFT_lower`, `preB_lower`, `within`); `BoolB1e8.concatFormB`, `W`, `BE`, `WE` |
| 198 | `Flushes::counted` | P5's `CountedF.SpecF` with no stop, under `Fits` of `cntBudget` | `Proof/Layout/CountedB` (`cntBudget`, `PreB`, `SpecB`, `PPreB`, `ppre_of`, raise lemmas, `pairBF_lower`, `pair_fits`, `finB`, `CPreB`, `CPostB`, `midB`, `next_chainA`, `total`, `preB_lower`, `within`); `BoolB1e8.countedB`, `W`, `BE`, `WE` |
| 197 | `Flushes::memory` | P5's `MemoryF.SpecF` with no stop, under `Fits` of `memBudget` | `Proof/Layout/MemoryB` (`memBudget`, `PreB`, `SpecB`, `KPreB`, `KPostB`, `mem_fits`, `total`, `preB_lower`, `within`); `BoolB1e8.memoryB`, `W`, `BE`, `WE` |
| 196 | `Flushes::memory_cols` | P5's `MemoryColsF.SpecF` with no stop, under `Fits` of `mcBudget` | `Proof/Layout/MemoryColsB` (`mcBudget`, `PreB`, `SpecB`, `MPreB`, `MPostB`, `next_finA`, `next_finB`, `mc_fits`, `total`, `preB_lower`, `within`); `BoolB1e8.memoryColsB`, `W`, `BE`, `WE` |
| 210, 195 | `memory_if`, `Flushes::bytecode` | not done | see Not done |

All 20 `Table/BoolB1e8` theorems, and every new `total` and `within`, pin `#guard_msgs in #print axioms` at `[propext, Classical.choice, Quot.sound]`.

Each `Table` pair comes in the two forms of batches 5 to 7: at every `e₀.lowerHeap h` with `hend` of `e₀` (the functional contracts of P5 hold only at the image's heap end), and at a plain `env` through `Env.raise` (`…E`, under `hlo`).

## Decisions

### D1. Budgets over the `Form`s' Model values, not `FormSizeB`'s memory reads

- **What.** `SpecExtendFormB.formsB fs = Σ_f (40 |f.terms| + 7 + Σ_t (8 |t.1| + 7))`, a function of the Model list `fs` the functional precondition names (`SrcIn`'s `ElemsAt 24 (FormIn lo hi)`). Every later budget is built from it: `ccBudget` (concat), `cntBudget` (counted), `memBudget`, `mcBudget`.
- **Why.** `FormSizeB.formsBudget` reads the source's headers from memory at entry. A caller states its callee's budget at entry, so a memory-read budget would need a keep lemma at every call (the slices are copied into frames and their buffers survive several calls). A Model budget is constant across memory changes: `concat`'s budget is fixed by `fs0`, `fs1`, `fs2`; `counted`'s second `concat` reads `col`'s fresh `Form`, whose Model value `Model.colRust (a3, 0)` is known at entry (`batch 7`'s Not done asked for exactly this).
- **Claims.** In the run, the terms' block size is `40 * vecLen` with `vecLen = f.terms.length` (`formIn_parts`), and each monomial clone's `x12 = f.terms[t].1.length` (`src_of`'s `Src`), so each charge matches the Model term.
- **Evidence.** `outerB`'s `hb2` (`alloc`'s bound rewritten through `s40`, `hFLl`) and `innerB`'s `hL16`, `mono_room`.

### D2. 202 (`SpecExtendFormB`): parts copied, continuations given `NEXT ≤ N`

- **What.**
  - `seBudget fs regs m = rsvB regs m + formsB fs`, with `rsvB = (2 cap + len + cnt + 8) 24 + 7` read at entry. That is `ReserveB.reserveBudget 24` at the call: `reserve` is charged even though it never grows here (`PreT` has room). An upper bound, and simple to state.
  - The parts `joinF`, `backF`, `afterF`, `innerF`, `outerF`, `totalF` are copied. The three that do not allocate (`joinB`, `backB`, `afterB`) take a bound `N` and pass `NEXT ≤ N` to their continuations: their stores keep `NEXT` (`n3`, `n7`).
  - `IInvB` is `IInvF` with `NEXT + monosB (f.terms.drop t) + rb ≤ heapEnd`. `OInvB` is `OInvF` with `NEXT + formsB (fs.drop j) ≤ heapEnd`.
  - In `innerB`, `afterB` runs with `N = NEXT m1`, the memory after the clone. `ih` gets `IInvB` back because `TInv`'s `t + q = len` fixes `t' = t + 1`.
  - Callees: `reserve` by `ReserveSpecBW`, `alloc` by `AllocW`, the clone by `AddScaledInsB.CloneBF`.
  - Two goals the executor used to close through `hstop` are refuted:
    - the length check against `isize::MAX / 40`, from `40 len < 2^63`;
    - `alloc` returning null, from `AllocPost`'s `NEXT ≤ result` and `NEXT ≥ 0x10000000`.
- **Why not the lowered-heap route** (`AddScaledB`): it would need raise and lower lemmas for `ArgsF`, `DoneT`, `DF`, `FormsT`, `TermsApart` and the post. Each copied part changes in only three to five lines.
- **Executor notes.**
  - `Fits` is sealed (`FitsS`, `PreBS`); unsealed, the entry's run timed out.
  - `reserve`'s two new goals (its size bound and its `Fits`) go through lemmas (`rsv_lt`, `rsv_fits`, `rsv_next`). Rewriting a `≤` goal there made `rw`'s closing `rfl` time out.
  - `hret1_25` and `hret1_26` are cleared after use: `omega` timed out unfolding `vecCap` of the prologue's store chain in them.
- **Claims.** `PreB = PreF ∧ Fits seBudget`. `reserve`'s size bound below `2^63` follows from `Fits` and `Windows.heapEnd_le`.

### D3. 199 (`ConcatFormB`)

- **What.** `ccBudget = 24 t + 7 + 3 rsvC t + formsB fs0 + formsB fs1 + formsB fs2`, where `t` is the lengths' sum and `rsvC t = (3 t + 8) 24 + 7`.
  - `rsvB_le` bounds each call's `rsvB` by `rsvC c`: from `Acc`, the capacity is `c` and the length `n`; the count is `l` (`cnt_of`); and `n + l ≤ c`.
  - `at74B`, `at96B` and `at112B` copy `at74F`, `at96F` and `at112F`, each taking the room for the slices it has left.
  - `finF` is reused unchanged.
  - `alloc` is taken by `AllocW`. The size check's failure is refuted by `sum_ok` (`t < 2^30`).
- **Claims.** The budget is a function of the Model lists alone. `tot_eq` ties `tot m a1` to the lengths.

### D4. 198 (`CountedB`): `pair` with its values at a lower heap end

- **What.** `cntBudget = ccBudget pre [counter] suffix + 62 + ccBudget pre [colRust (a3, 0)] suffix + pairBudget regs m`.
  - `pair_fits` gives `pairBudget` at the call from the entry's: `self`'s two capacity words lie at or above the stack top, and `keepM` keeps them.
  - `finB` and `midB` copy `finF` and `midF`.
  - `pair` is taken through `PPreB` (`PPreF` and `Fits pairBudget`), from `pairBF_lower`. It combines `pair`'s no-abort contract at `e₀.lowerHeap h` (`StateDerivedB.PFB`) with its functional contracts at `e₀` (`pairF_of`), by `HoldsT.of_holds_lower`.
  - The precondition is raised by `pairPreT_raise` (`formsT_raise`, `heldT_raise`, `flushesFormT_raise`).
- **Why.** The functional `pair` holds only at the image's heap end, because `grow_one`'s total contract needs it, so it cannot be used directly at the lowered env that `within` needs.
- **Claims.** `total` takes `pair` as one hypothesis, `hpair`, so the `Table` supplies it with `pairBF_lower`.

### D5. 197 (`MemoryB`) and 196 (`MemoryColsB`)

- **What.** Each is `MemoryF.totalF`'s or `MemoryColsF.totalF`'s run, with `constant` through `ConstBF`, `col` through `ColBF` and the callee through its `…B` with its heap use.
  - `memBudget = 47 + 62 + cntBudget` at the call, stated over the ghost `c` and the entry's `pairBudget`.
  - `mcBudget = 218 + memBudget addr c (valsM cols)`, with `218 = 2·47 + 2·62` for the longer path.
  - The calls' `Fits` goals close by `omega` from the executor's simplified bounds (`hretK_19`, `hretK_21`).
  - `next_finA` and `next_finB` keep `NEXT` through the stores before `memory`'s call.
  - `ColsKept` lowers because its static-data disjunct only lowers `heapEnd`.

## New `Pre` conjuncts: which call-site fact discharges each

`python3 campaign/scripts/sites2.py <name>`; the new conjunct is `Fits` of the budget in each case.

- **202** (`specExtend`, the `Form` instance): `concat` 47, 55 and 63 are discharged in Lean (`ConcatFormB.call_preB`). `Flushes::bytecode` 59 and 67 owe it (195 not done). Its budget there is `rsvB` of the vector it allocates plus `formsB` of `[constant(gpow(op))]` and `operands`.
- **199** (`concat`, the `Form` instance): `counted` 33 and 48, both discharged in Lean (`CountedB.total`'s first `cPreB_of`, and `midB`).
- **198** (`counted`): `memory` 33 is discharged in Lean (`MemoryB.mem_fits`). `memory_if` 59 and `bytecode` 100 owe it (not done).
- **197** (`memory`): `memory_cols` 75 is discharged in Lean (`MemoryColsB.mc_fits`). `flushes_arith` 239, `flushes_deref` 186 and `flushes_keccak` 319 owe `Fits memBudget`. Its terms are constants of their frames' `Form`s, plus `self`'s capacities at entry.
- **196** (`memoryCols`): `flushes_arith` 95 and 109, `flushes_deref` 174 and 200, `flushes_jump` 151, 165 and 179, and `flushes_set` 91 owe `Fits mcBudget`.

## New `Post` conjuncts: which caller uses each

There is no new functional post. Each `…W` adds `NEXT' ≤ NEXT + budget`:

- `specExtendFormW` is used by `concatFormB` (`SEPostB`, `call_postB`).
- `concatFormW` is used by `countedB` (`CPostB`, `cPostB_next`).
- `countedW` is used by `memoryB` (`KPostB`).
- `memoryW` is used by `memoryColsB` (`MPostB`).
- `memoryColsW` is for the `flushes_*` builders.

## Evidence

```
campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.MemoryColsB Rv64mc.Table.BoolB1e8
-> rc=0, Build completed successfully (6338 jobs).
```

- `BoolB1e8` imports all five new modules. Each commit was preceded by the same build of its modules, with exit 0.
- Warnings: 4 in the log, all the existing `Proof/Field/Reverse.lean` and `ESumBlockT.lean` module-system notes. There are none from the new modules.
- `lean-check.sh` times, each with no message:

  | file | time | peak |
  | --- | --- | --- |
  | `SpecExtendFormB` | 21 s | 5.2 GB |
  | `ConcatFormB` | 5.5 s | |
  | `CountedB` | 8.2 s | |
  | `MemoryB` | 8.2 s | |
  | `MemoryColsB` | 10.4 s | |
  | `Table/BoolB1e8` | 2.3 s | |

- No heartbeat options are set.
- `grep -n "sorry\|admit\|native_decide\|bv_decide\|implemented_by\|^axiom\|maxHeartbeats\|trace_state\|—\|–"` over the six new files is empty. No line exceeds 120 characters (Python `len`).
- Docs:
  - `README.md`: the `Proof/` bullet and the `Table/` list (`BoolB1e8`).
  - `notes/total-status.md`: the B rows for 202, 199, 198, 197 and 196 in "No-abort contracts".
- `git status` is clean.

## Not done

- **210 `memory_if`.** It calls `counted`, whose no-abort contract (`CountedB`) takes P5's functional precondition: `self` holding `fl`, and `a`, `form`, `b` holding Model lists, all `FormIn` below `NEXT`. Its budget is a function of those values. Establishing them at `memory_if`'s call is the functional `memory_if` proof P5 has not done (P5g's Not done: the `SelfV`/`OthV` chain over `col`, `prod`, two `add`s). Duplicating it here is what the track brief rules out. Once P5's `MemoryIfF` lands, `MemoryIfB` is `MemoryB`'s recipe, budget `col + prod + two asBudget + cntBudget` at the call.
- **195 `Flushes::bytecode`.** The same obstacle: it calls `spec_extend` twice and `counted`, whose budgets read the `Form`s' Model values (`[constant(gpow(op))]`, `operands`), and P5 has not done its functional proof (`BytecodeT`'s 714 lines with values). The no-abort contracts it needs are now all in place: `SpecExtendFormB`, and `CountedB` at site 100.

## Where to look hardest

1. `SpecExtendFormB.innerB`: `afterB`'s continuation with `N = NEXT m1`, and the `t' = t + 1` step (`hT'.1.2…2.1`, the fifteenth conjunct of `TInv`, `t + q = len`). Also `mono_room`'s charge against the clone's `x12` (`hL16`).
2. `SpecExtendFormB.outerB`'s `hB` rewrite `cnt - (k + 1) = j` and `formsB_drop`. Also the two refutations: the length check, and `alloc`'s null result.
3. `ConcatFormB.rsvB_le` and `ccBudget`'s `3 rsvC t`, which is an upper bound per call because `n + l ≤ t`.
4. `CountedB.pairBF_lower`: `of_holds_lower`'s `hpre` (`pairPreT_raise`), and the post merged from `PPost` at the lowered env with `PPostF` at `e₀`. `FlushesIn` reads only `NEXT`.
5. `MemoryColsB.mc_fits`, the `218` bound on the longer path, and `next_finA`/`next_finB` used in both the folded and the unfolded form (the goal's memory appears both ways).
6. `MemoryB.mem_fits`'s `r13`: `counted`'s `x13` at the call is `memory`'s `x12`, tied to the ghost `c`.

# Defence: wave 8 track B3a, batch 1 (MainSpecB: top level)

- Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-boolb-b3a`.
- Base `3fe21e2f5`, head `277767ae6`, diff range `3fe21e2f5..277767ae6`.
- Commits: `277767ae6 feat(formal): rv64mc Input::word and Input::digest with no abort (wave 8 track B3a batch 1)`.
- Files: `formal/rv64mc/Rv64mc/Proof/Runtime/InputWordB.lean`, `Rv64mc/Proof/Runtime/InputDigestB.lean`, `Rv64mc/Table/BoolB3a.lean` (new); `README.md`, `notes/total-status.md` (two rows at the end of the no-abort table, one note after it), `notes/walk-obligations.md` (one bullet).

## Item 1: `Input::word` (4) and `Input::digest` (5) with no abort

### D1. `Input::word`: the total contract's one stop ruled out by the precondition

- **What.** `InputWordB.WordPreB env := WordPreT env ∧ m[inputLenAt a0] ≠ 0`; `InputWordSpecB := HoldsT (WordPreB) WordPost WordOut` (no stop). `noAbort : InputWordSpecT → InputWordSpecB`. `keepsNext : InputWordSpecB → InputWordSpecN → HoldsT (WordPreB) (WordPost ∧ next' ≤ next + 0) WordOut`.
- **Why.** `InputWordT.total` already stops only at `WordStop` (`a0 = 2` and the slice empty at entry). Under `WordPreB` that set is empty, so `HoldsT.mono_stop` (which passes the entry's `Pre`) narrows it to `False`. No re-stepping. `NEXT` comes from the partial `InputWordSpecN` (`WithNext`) by `HoldsT.of_holds`, not from `HoldsT.within`: `within` would need `WordPreT` at `env.lowerHeap NEXT`, whose slice bound `ptr + 8 len ≤ heapEnd` fails there (the input lies below `0x20000000`, and nothing in the pre puts `NEXT` above it).
- **Claims.** Budget `0`, literally (`+ 0`), below `2^30` trivially. No heartbeat raised.
- **Pre at the call sites** (`sites2.py word`: `Input::digest` 11, 15, 19, 23; `main` inlines its own reads, `cg.json`'s `Main` callees have no `Input.Word`): `WordPreT` as `InputDigestT.totalB` discharges it; the nonempty slice is new and discharged inside `InputDigestB.noAbort` (D2).
- **Post users.** `Input::digest` (D2): `WordPost` for `ReaderB.next` and `len_next`.

### D2. `Input::digest`: `totalB`'s run over D1 with the length carried

- **What.** `DigestPreB env := (DigestPreT ∧ ReaderB (a1)) ∧ 4 ≤ m[inputLenAt a1]`; `InputDigestSpecB := HoldsT DigestPreB (ReaderB a1 at exit) DigestOut`. `noAbort` is `InputDigestT.totalB`'s proof with `InputWordB.InputWordSpecB` in place of `InputWordSpecT`. The executor leaves, per call, the old `ReaderT` implication goal and a new `len ≠ 0` goal (8 goals, then the stores); `len_of_eq` (through the prologue's six saves, `rd6`), `len_next` (one word per `WordPost`) and `lenNe` close the new ones with `k = 3, 2, 1, 0`. The stores part is `storesB` unchanged (its `hpre_27`/`hpre_28` renumbered to `hpre_28`/`hpre_29` by the new conjunct).
- **Why.** The brief asks `Input::digest` with no abort; its only abort is `Input::word`'s on an empty slice, ruled out by four words at entry.
- **Claims.** Budget `0`. No heartbeat raised (the file checks in 6.5 s).

### D3. `withNext`, `keepsNext`, `shortStop`: what `main` will call it by

- **What.** `PostW env := (ReaderB a1 ∧ InputDigestPostS) ∧ next' ≤ next + 0`. `withNext`: any contract of `Input::digest` whose pre implies `DigestPreT`, with any stop, combined with the partial `InputDigestSpecS` (`HoldsT.of_holds`) gives `PostW`: `NEXT`'s doubleword is aligned (`Windows.nextAddr_aligned`) and its eight bytes are below `stackLimit` (`env.layout`), so `OffStack`, outside the result (at or above `sp`) and the reader (at or above `stackLimit`), and `InputDigestPostS`'s byte frame keeps them (`getMem_eq_of_bytes`). `keepsNext := withNext noAbort`. `shortStop`: from `InputDigestBSpecT`'s precondition (no length bound), `PostW`, stop `DigestStop := a0 = 2 ∧ len < 4`, by cases on `4 ≤ len` as `HoldsT.budget` does: the no-abort contract where four words are left, `InputDigestBSpecT` (`AbortStop`) otherwise, the stop then meeting `len < 4`.
- **Why.** `main` calls `Input::digest` at `Main` 50 (public input) and 222 (each sibling, `L.s1`, `L.s7`) whether or not four words are left: on an input that does not decode it may abort there, which `MainStopB` allows only with `decodeInput words = none`. A no-stop contract under `4 ≤ len` alone cannot be called there; `shortStop`'s precondition is exactly what `MainT.s28`/`MainT.sSb` already discharge for `InputDigestBSpecT`, and its stop is what `main`'s decoder invariant turns into `decodeInput words = none` (`readDigest` reads four words). `InputDigestPostS` carries the advanced reader and the bytes, which the decoder invariant needs too.
- **Pre at the call sites.** `sites2.py`-equivalent for `main` (indirect sites, `Gen/Tmpl/Main.lean` `Link.WF.s1`, `s7`): `DigestPreT ∧ ReaderB` by `MainT.s28` (step 50) and `MainT.sSb` (step 222), as `notes/total-status.md` line 118 records for `InputDigestBSpecT`. `4 ≤ len` is not asked by `shortStop`. Recorded in `notes/walk-obligations.md` and after the no-abort table.
- **Post users.** `main`'s no-abort proof (not written): `ReaderB` for the next call (as `MainT` today), `InputDigestPostS` (reader `+32`, `-4`) for the decoder invariant, `NEXT` kept for the heap accounting.

### Evidence

```
$ campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Runtime.InputWordB Rv64mc.Proof.Runtime.InputDigestB Rv64mc.Table.BoolB3a > build3.log; echo rc=$?
rc=0
Build completed successfully (5044 jobs).       (grep -ci warning build3.log: 0)
$ campaign/scripts/lean-check.sh Rv64mc/Proof/Runtime/InputDigestB.lean
time 6.57 s, peak 3298708 KB                     (rc 0, no message: every #guard_msgs pin matched)
```

Pins `[propext, Classical.choice, Quot.sound]` on `InputWordB.noAbort`, `keepsNext`, `InputDigestB.noAbort`, `keepsNext`, `shortStop` and on the five `Table` theorems `BoolB3a.inputWordB`, `inputWordW`, `inputDigestB`, `inputDigestW`, `inputDigestBS`. No `sorry`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`; no option raised; lines at most 120 characters (checked by character count); no en or em dash. The `Table` theorems hold at every `env` with no hypothesis (`RuntimeT.inputWord`, `RuntimeT7i.inputDigestB`, `RuntimeP8P2c.inputWordN`, `inputDigestS` take none).

## Item 2: the plan for `walk` 42, `verify_execution` 214, `main` 7 with no abort

No Lean statement is given; this is the plan.

### P1. Shape of the three contracts

- **`walk` (42).** No ground-state fact at entry: `Transcript::new` (43) sets `Ground false` itself (B1c note), so the transcript facts start inside. `PreB` adds to `WalkT.PreT`: the proof's stream `Placed` (`TranscriptOkB.StreamPlaced`, a heap `Vec` `main` built), the openings `Placed` (for 66's `merkle`), the bytecode's `BPos`/`BlocksW` and length word (for 48's `Bytecode::evaluate`, from `Bytecode::new`'s `PostB`), the bytecode `Placed` (`ArgsPlaced` for 45, a stack local of `main`), the bytecode length `< 2^15` (validated), and `Fits env (fun _ _ => wB)` with **`wB` a closed constant**. Every size `walk`'s callees are charged at is bounded by a check before the call (`log_memory ∈ [1,30]`, rows `≤ 2^30`, `stack_log ∈ [16,30]`, `log_inv_rate ∈ [1,4]`, `depth < 64`, `log_steps ∈ [9,30]`, the claims' count), so a constant budget avoids a budget that reads values `walk` computes (the compounding pitfall of `FlushesKeccakB.preB_false`). `PostB := WalkT.PostT` (`True`) and the transcript's ground state is irrelevant after `finish`.
- **`verify_execution` (214).** `VerifyExecutionT.tail_totalS` at `walk`'s `PreB` and no stop: minutes.
- **`main` (7).** `MainSpecB Rv64mc.env (liftProg fns) main need`, i.e. `HoldsT … (MainPre env words) MainPostT (Stop := MainStopB words)` for `words.length < 2^16`. `main`'s budget at entry (`NEXT = heapStart`): `mB := decB + nbBudget(n) + wB`, with `decB` the decoder's reservations and `n < 2^16` the bytecode count. `MainPostT` (`a0 ∈ {0,1}`) and `MainStopB` (`a0 = 2 ∧ decodeInput words = none`).

### P2. `walk`'s budget: the sum of its callees', each proved below the heap

Worst case over the shapes the checks allow (bytes; `#eval`s run on this branch from `runW8b3a/evalc.lean`):

| callee (call pc in `walk`) | budget | worst case | where it is proved below `2^30` |
| --- | --- | --- | --- |
| `alloc(48)` table rows (104) | `48 + 7` | 55 | `AllocB` |
| `next_scalars(8)` (54), `next_scalars(2)` (202) | `71 + (48 c + 151) c` | 4,351; 565 | `NextScalarsB` (closed) |
| `build_layout` (158) | `blBud 6` | 59,210,530 | `BoolB1eFits.buildLayoutFits` |
| `read_ood` (242) | `64 stack_log + 160` | 2,080 | `ReadOodB` |
| `verify_bus_balance` (266) | `bbBudget` | 747,560,405 at `d = 63`, `lm = lb = 30` (planned) | not yet: track B2c batches 5/6 (`runW8b2c5/PLAN48.md`) |
| `powers` (502) | `16 (n_constraints + 3) + 7` | under 4,000 | `PowersB` |
| `dot`, `grind_check`, `sample`, `n_constraints`, `grinding_bits` | 0 | 0 | B rows (`grinding_bits` needs a `W`, P5) |
| `table_sumcheck` (568) | `ts e 6 3` | 2,705,964 at `e = 63` | `TableSumcheckB.ts_lt` |
| `Vec<E>::clone` ×3 (706, 858, 954) | `16 len + 7` | 3 × 1,031 (`len ≤ 64`) | `CloneB` |
| `do_reserve` (756), `grow_one<ColumnClaim>` ×3 (908, 1008, 1132) | `(2cap + len + n + 8)·48 + 7`, `(3cap + 9)·48 + 7` | about 0.25 M together (`≤ 160` claims) | `DoReserveB`, `GrowOneB` |
| `from_elem::<E>` public point (838) | `64 n + 160` | 2,080 | `FromElemB` |
| `multilinear_eval::<K>` ×2 (872, 968) | `mlkBudget` | 2 × 90,542 | `MultilinearEvalKB` |
| `verify_keccak` (1080) | `vkB (log_steps - 3) 12` | 20,888,844 at `log_steps = 30` | `VerifyKeccakB` (`fitK`; a closed `< 2^30` lemma at `n ≤ 27` to add) |
| `ring_switch` (1178) | `56820 + 64 · 64` | 60,916 | `RingSwitchB` |
| `box_new_uninit` (1266) | 87 | 87 | `BoxNewUninitB` |
| `extend_desugared` (1328) | per claim `osBudget ≤ 400·60 + 2300`, plus `reserve` | about 4.2 M (`≤ 158` claims) | **missing** (P5) |
| `grow_one<StackClaim>` (1340) | `(3cap + 9)·80 + 7` | under 0.13 M | `GrowOneB` |
| `verify_stacked_opening` (1394) | `svBudget` | `< 2^24` = 16,777,216 (`≤ 512` claims) | `VerifyStackedOpeningB.svBudget_lt` |
| `memcpy`, `from_halves`, `halves`, `committed`, `finish`, `Transcript::new`, drop glues | 0 | 0 | `memcpyW`, `digestFromHalvesW`; the rest need `W`s (P5) |

**Total `wB` about 8.52e8** (`59.2 M + 747.6 M + 2.7 M + 20.9 M + 16.8 M + 4.2 M + under 1 M`), below `2^30 = 1,073,741,824` by about 2.2e8. 48 is 88% of it. **`main`:** `nbBudget(n) = 2132 n + 25224 K + 65` (`K = ⌈n / 2^14⌉`, `BytecodeNewPartsB`) is 139,821,581 at `n = 2^16 - 1` (the input bound; `Bytecode::new` is charged before it validates, so its `Fits` must hold at every `n < 2^16`, not only at valid sizes), `decB` at most about 2.1 M (at most 31 bytes per input word: a phase header 24 per word, a path header 56 per three words, 8 per leaf, stream or sibling word, plus `alloc`'s rounding 7 per allocation, at most one per word), so `mB ≈ 9.94e8`, against `heapEnd - heapStart = 0x78000000 - 0x20000000 = 1,476,395,008`: a margin of about 4.8e8 (33%), and below `2^30` by about 8e7 only. **Prove `wB < 2^30` and `mB ≤ heapEnd - heapStart` (not `mB < 2^30`)**: `mB`'s distance to `2^30` is 7% and would vanish with a small loosening of 48's budget. `MainSpecB`'s `Fits` at entry is then `heapStart + mB ≤ 0x78000000`, `decide`-able once `mB` is closed (mind the closed-`Nat`-sum pitfall: state `mB` over variables and close each step with small lemmas).

The `Fits` chain: each cut of `walk` carries `NEXT ≤ NEXT₀ + c_k` with `c_k` the prefix of `wB` before that cut, as variables tied by `rfl` (`cA` to `cN`, as `TableSumcheckB`/`VerifyKeccakB` do), so that each callee's `Fits` is `NEXT₀ + c_k + budget_k ≤ NEXT₀ + wB ≤ heapEnd`. Every `W` theorem used must hold at every `e₀.lowerHeap h` (or at a plain `env`) as the callees' rows state.

### P3. Every callee obligation `walk` owes, and where `walk` gets it

From `notes/walk-obligations.md` and the notes after the no-abort table:

| callee | obligation | where `walk` gets it |
| --- | --- | --- |
| transcript (`next_scalars`, `grind_check`, `sample`, `read_ood`, `sumcheck` callers 48/54/60/66) | ground state `none` at every absorb, `next_scalar`, `grind_check` | `Transcript::new` sets `Ground false` (S0); each callee's `PostB` keeps it unless `Err` (`ReadOodB.PostB`, `TableSumcheckB.PostX`, `VerifyKeccakB.PostB`, 48's planned post); `sample` (486, 772) after `grind_check(grinding_bits(n_powers - 1))`: `n_powers ≥ 3` so the bits are `≥ 0` and a sample follows at once (`Sponge::absorb`'s assert never reached) |
| `next_scalars` (54, 202) | stream `Placed`, `Fits nsBudget` | stream `Placed`: `walk`'s `PreB` (owed by `main`); `Fits` from the prefix |
| `build_layout` (158) | `RowsB` (`x14 = 6`), `ArgsPlaced` (bytecode `a1` 32 bytes, rows `a3` `8 a4` bytes), `Fits blBudget` | `x14 = 6` by the template; bytecode `Placed` from `PreB` (stack local of `main`); rows from `alloc(48)` at 104 (below `NEXT`); use `BoolB1e19.buildLayoutW` with `HoldsT.of_holds` of the functional `LayoutP8P5oE.buildLayoutW` (`BuildLayoutF.specWA`) for `LayoutOk`/`LayoutOkI` (its separation `x10 + 192 ≤ x11 ∨ x11 + 64 ≤ x10`, slot `sp + 0x2c0`, and `rows ≠ []`) |
| `read_ood` (242) | ground `none`, stream `Placed`, `Fits` | after `next_scalars(2)` (`LenEq`, ground kept) |
| `verify_bus_balance` (266) | planned `PreB`: `BusBalT.PreTB`, ground `none`, stream `Placed`, `LayoutAt l bc ∧ LayoutOkI l` (with the `heights` field, B2c5 item 1), `BytecodeOk` (`PosW` from `BPos`), `Fits bbBudget`; functional route also `bc.len < 2^64` | `LayoutAt`/`LayoutOkI` from `build_layout`'s functional post (row above); `BytecodeOk`: `walk`'s `PreB` (owed by `main`: no write into `[NEXT at new's entry, NEXT at evaluate's call)` but fresh allocations, so `BPos` holds at 48's call); ground from `read_ood`'s `PostB` |
| `dot(form_powers, bus.totals)` (526) | equal lengths (`DotB.safeB`) | `form_powers` has `N_TREES = 3` elements (`powers`' `PostT` length `n_constraints + 3`, split at `n_constraints`); `bus.totals` length 3: **48's `PostB` must state it** (not yet planned in `PLAN48.md`) |
| `split_at` (panic at 506) | `n_constraints ≤ n_powers` | `powers`' length `n_constraints + 3` with no wrap (`n_constraints` the sum of six `N_CONSTRAINTS`, constant) |
| `table_sumcheck` (568) | `Shape` P0 to P5, ground `0`, stream `Placed`, `Fits tsBudget` (`depth < 64`, `t = 6`, `f = 3`) | P0 six heights: the layout's `table_log_heights` (`LayoutOkI`); P1 heights `≤ bus.point.len`: `LayoutOkI.heights` and 48's point of `depth` elements (48's planned post); P2 opcodes `< 6`; P3 `constraint_powers` of `ncSum 6` elements (the split); P4/P5 `FormsAt` with `FormIdxOk (TABLE_WIDTHS[opcode])`: 48's planned post (`FormIdxGlue.rowsIdxOk_foldl_sideStep`, `LayoutOkI.idx`) |
| bounds at 1052, 1058 | `evaluations.len() > 5`; `values[OP_KECCAK].len() ≥ 65` | **missing**: `TableSumcheckB.PostB` gives `RowsT` (each row two `VecT`s) but not the rows' count `6` nor each row's values `TABLE_WIDTHS[k]` (`92` for Keccak) nor its point's length (the table's height). A third contract of 54 (`RowsLen`) is owed (P5) |
| `public_point[0]` (bounds at 842) | `committed(MEMORY_0).variables ≥ 1` | `LayoutOkI`: the memory placement's variables are `log_memory ≥ 1` (`build_layout` checks `[1,30]`) |
| `committed` (804, 1218) | none (returns `Err` on a missing column) | a `W` (P5) |
| `multilinear_eval::<K>` (872, 968) | `MultilinearEvalKB`'s pre: two values, one coordinate | the template's constants |
| `verify_keccak` (1080) | ground `none`, stream `Placed`, `8 < depth ≤ 12`, `Fits vkBudget` with `n = log_steps - 3` | `LayoutOkI`'s Keccak shape (`log_steps ∈ [9,30]`, depth `12`); the point and slices from 54's `RowsLen` (any length passes: `verify_keccak`'s shape check returns `Err` on a mismatch, `VerifyKeccakB.ent_ne`) |
| `ring_switch` (1178) | `RingSwitchB.PreB`: the point `log_steps + 6`, `64` slices, `Fits rsBudget` | `VerifyKeccakB.PostB` (unless `Err`: the inputs' point of `log_steps + 6` with `64` slices) |
| `extend_desugared` (1328) | to be written: per claim `ColOk` (a committed column) and `variables ≤ stack_log` (`OnStackW.Bound`, `OnStackBound.of_buildLayout`), `Fits` | the column claims: 48's (`MEMORY`/`BYTECODE` framework columns), the table claims (`GLOBAL_COLUMN_BASES[k] + local`, `local < TABLE_WIDTHS[k]`, from `RowsLen`), the public ones (`MEMORY_0`, `MEMORY_1`), Keccak's `QKECCAK`; all committed by `LayoutOkI` |
| `verify_stacked_opening` (1394) | stream `Placed`, `StackClaimsOk log_n` (with `≤ 512` claims), claims `Placed`, `Fits svBudget` | count `≤ 1 + 158 + 1 = 160` (`2` bus claims, `Σ TABLE_WIDTHS = 13 + 13 + 7 + 14 + 14 + 92 = 153`, `2` public, `≤ 1` Keccak); `StackClaimsOk stack_log`: the ring claim's `PlacedRing(QKECCAK)` (placement `variables ≤ stack_log`), each `on_stack` claim's (from 64's post), `Eq(ood_point)` of `stack_log` elements (`ReadOodB.PostB`'s `vecLen`); claims a heap `Vec` (`box_new_uninit`, `grow_one`) |
| `finish` (1408) | none | a `W` (P5) |
| `alloc` null branch (106 → `handle_error`) | refuted | `AllocB`: under `Fits` it returns non-null |
| bounds/slices at 92, 96, 136 (`announced[0]`, `[1..7]`, `[7]`), 216, 218 (`halves[1]`, `[0]`) | refuted | `next_scalars`' `LenEq` (`BoolB1c4.nextScalarsBL`): 8 and 2 elements |

### P4. Cut points (from `WalkT/Cuts.lean`) and a split for parallel workers

The B proof reuses `WalkT`'s cuts and parts (`S0`..`S10`, `P45`, `P48`, `P66`, the exits `X712`, `X192`, `X236`, `X201`), each invariant `I_k` extended with `NEXT ≤ NEXT₀ + c_k`, the ground state, the stream `Placed`, and the shape facts read later (`LayoutOkI l` with `LayoutAt`, the lengths of `announced`, `halves`, `ood_point`, the powers, the rows, the claims' count and `StackClaimsOk`-readiness). Fix these joins first (one worker, `WalkB/Cuts.lean`), then four workers in parallel, each owning consecutive parts and keeping to `PROVING.md`'s twelve-call part size:

1. **W-A (`I14` to `I129`):** `S0` (`Transcript::new`, `Ground false`), `S1` (`next_scalars(8)`, `alloc(48)`, the refuted 92, 96, 106, 136), `P45` (`build_layout` B with the functional post), `S2` (`memcpy`, `next_scalars(2)`, `from_halves`, `read_ood`, the refuted 216, 218, the `stack_log`/rate checks).
2. **W-B (`I129` to `I285`):** `P48` (48's B, once it exists), `S3` (`n_constraints`, `grinding_bits`, `grind_check`, drops, `sample`, `powers`, the refuted 506), `S4` (`dot`, `table_sumcheck` with `Shape`).
3. **W-C (`I285` to `I661`):** `S5` (clones, `do_reserve`, `sample`, `halves`, `committed`, `from_elem`, `multilinear_eval::<K>` ×2, `grow_one` ×2, the refuted 842, 1052, 1058), `S6` (`verify_keccak`), `S7` (`grow_one`, `ring_switch`, `committed`, `box_new_uninit`). The `slice_index_fail` call at 1246 lies in `S7`'s range but is reached only from 96 (`announced[1..7]`), so it is W-A's.
4. **W-D (`I661` to the return):** `S8` (`extend_desugared`), `S9` (`grow_one<StackClaim>`), `P66` (`verify_stacked_opening`), `S10` (`finish`), the exits (drops), then `total`, `within`, the `Table` theorems and `wB < 2^30`.

`verify_execution` and `main` follow (one worker each, `main` after a Lean-only decoder lemma file).

### P5. Prerequisites still missing (before or beside the workers)

1. **48's no-abort contract** (track B2c batches 5/6, in flight), with its `PostB` extended by what `walk` reads after it: `bus.totals` of 3, the forms `FormsAt` with `FormIdxOk`, the point of `depth` elements, the claims' columns and points (for 64), ground `none` unless `Err`.
2. **`table_sumcheck` 54's rows' lengths** (`RowsLen`): six rows, row `k`'s values `TABLE_WIDTHS[k]`, its point the table's height: a third contract over `TableSumcheckB`'s run (finding of this plan; the current `PostB` does not give it, so 1052 and 1058 cannot be refuted).
3. **`extend_desugared` 64 with no abort** (no row yet): over `OnStackB` (130) and `DoReserveB`, its post giving `StackClaimsOk stack_log` for the claims it pushes and their count.
4. **`W` (budget 0) theorems for `walk`'s non-allocating, non-aborting callees**: `Transcript::new` 43, `halves` 56, `committed` 57, `grinding_bits` 50, `finish` 67, the drop glues 68, 69, 70 (the bump allocator never frees: they write no `NEXT`). Through `HoldsT.within` where the pre is stable under `lowerHeap`, else through a byte-frame argument as D3.
5. A closed `vkB n 12 < 2^30` at `n ≤ 27` (the value is 20,888,844; only `fitK` exists).
6. **`main`'s decoder invariant** (Lean only, first): each `MainT` cut (`I28`, `I64`, `ICp`, `I93`, `IPh k`, `IPa k i`, `ILf`, `ILe`, `ISb k i j`, `IPs`, `IPe`, `I237`) gains a ghost `rest : List Word` (the reader's slice holds `rest`) and a reader continuation `K` with `decodeInput words ≠ none → ∃ v, K.run rest = some (v, [])`; at each of `main`'s 15 abort branches (labels 14, 18, 52, 74, 75, 88, 92, 132, 169, 171, 175, 198 to `halt` at 277, 237 the leftover, and the four `try_allocate_in` `Err`s at 106, 147, 185, 214 to `handle_error`) the continuation's next step fails on `rest`, so `decodeInput words = none`, or (for the reservations) a decodable `rest` bounds the count (`n · words-per-item ≤ rest.length < 2^16`), so `try_allocate_in`'s `Fits` holds. `Input::digest`'s `DigestStop` (`len < 4`) is one such step (`readDigest`).

### P6. Riskiest obligations

1. **48** is 88% of `walk`'s budget and its post must grow (P5.1); everything after 266 in `walk` reads its post. The heap holds `mB` with a 33% margin, but `wB` is only 1.26× below `2^30`: a looser `bbBudget` (e.g. at `d = 63` with larger `lm`, `lb` or side-loop bounds) could push `wB` past `2^30`; then prove `wB` against the heap minus `decB + nbBudget(2^16)` instead.
2. **`StackClaimsOk` for 66** across four producers (48's claims, the table claims, the public claims, Keccak's) through `extend_desugared` 64, which has no no-abort contract yet; the representation is enums with `Vec` payloads.
3. **`BytecodeOk` from `main` to 48**: `BPos` must survive `walk`'s prefix (S0 to `P48`): every write between `Bytecode::new`'s return and `evaluate`'s call is to fresh memory or a frame, stated as a frame fact in `walk`'s `PreB` and carried by every cut up to `I129`.
4. **The `Fits` prefix sums** across 15 parts with closed constants (`blBud 6`, `gk 63`, `ts 63 6 3`): the closed-`Nat`-sum pitfall (`PROVING.md`); state every `c_k` over variables.
5. **`main`'s decoder invariant**: new vocabulary threaded through three nested loops (`IPh`, `IPa`, `ISb`) and two copy loops.

## Not done

- No Lean for item 2, as the brief asks (a plan only).
- No `W`-style budget lemma beyond the literal `+ 0` for `Input::word`/`Input::digest`: their budgets are the constant `0`.
- The `walk` total `wB` above is an estimate assembled from the callees' proved or planned bounds and `#eval`s; 48's figure is `PLAN48.md`'s, not a proved bound, and `extend_desugared`'s is estimated from `OnStackB.osBudget`.

## Where to look hardest

- `InputDigestB.withNext`: the `OffStack`/`InRange` arithmetic that puts `NEXT`'s eight bytes outside the result and reader (`hpre`'s `DigestPre` components `.1.2.2.1`, `.1.1`).
- `InputDigestB.shortStop`'s stop: `DigestStop` reads the entry's length; check it is what `main`'s decoder invariant can use (the reader is `a1`, `main`'s `sp + 0x48`).
- P5.2 (`table_sumcheck`'s missing rows' lengths) and the claim in P3 that `walk`'s bounds at 1052 and 1058 are the `evaluations[OP_KECCAK]` index and the `values[40..65]` slice (template labels 526, 529 branching to the tails at 759 and 748, arguments `5` and `(40, 65)`).
- P2's `mB` against `2^30` (7% margin): whether `MainSpecB`'s budget should be stated against the heap.

## Coordinator note (review R1)

The Lean is clean. Plan corrections: `Vec<E>::clone` (706) and `do_reserve` (756) sit inside S5's nested column-claims loop (template 642 to 763), so the clone runs 153 times (about 0.16 M, not 3 × 1,031) and S5's invariants need a running `NEXT` bound per row and value, which depends on `RowsLen` (P5.2 is needed for S5's budget too). `main` has five `try_allocate_in` error branches (label 63, the stream's `collect`, was missing). `Bytecode::new` validates first; its budget must fit every n because `PreB` asks `Fits nbBudget(n)` at entry. Choose between proving `main` in one go with `MainStopB` (needs `shortStop`) and splitting on `decodeInput` (`inputDigestW` suffices) when `main`'s proof starts. `inputWordW` has no user yet.

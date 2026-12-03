# Review, round 1: the seven `Flushes` contracts (wave L2, `flushes_arith` of L3)

- **Worktree / branch / head:** `leanVM-t14`, `formal/rv64mc-faithful-wl1b`, `19472ebdaf`. Read-only review.
- **Scope:** `StateDerivedC`, `CountedC`, `BytecodeFC`, `MemoryC`, `MemoryColsC`, `Closure3C`, `FlushesArithC` and `TablesFlushesBudget` in `Rv64mcFaithful/ProofF/Layout/Flushes/Defs.lean`, with `campaign/faithful/wl2-defence.md`, `contract-fuzz/contracts/flushes.py`, `fuzz_flushes.py`, `sim_tables_budget.py`, the `run_flushes_*` logs, and the freeze conditions m1, m3, m4 of `review-wl3-tablesc.md`.
- **Checks run:** `lake build --no-build Rv64mcFaithful.ProofF.Layout.Flushes.Defs` is up to date (rc 0). The seven listings (`scratchpad/run-wl2/*.s`) read against `crates/verifier/src/layout.rs:153-195, 231-245, 322-336` and `Rv64mc/Model/Layout.lean:309-351, 593-605, 656-665`. Two scratch files under `scratchpad/review/wl2/` (`Chk.lean`, `Chk2.lean`, both rc 0 through `lean-slot.sh`). `sim_tables_budget.py` rerun (137,248). The `.rodata` words at `0xa0000388`, `0xa00003f0`, `0xa0000400` read from `out/genF.elf`.

## Verdict

**Accept all seven contracts as frozen. No critical and no major finding. Nine minor findings**, none of which changes a frozen statement. m1, m3 and m4 of the `TablesC` review are met, m1 with the reservation of finding 1 (the sum is checked in Python only, and the Lean name for it is not an obligation about `tables`).

| contract | verdict | notes |
| --- | --- | --- |
| `StateDerivedC` | accept | findings 2, 6, 7 |
| `CountedC` | accept | findings 2, 6, 7 |
| `BytecodeFC` | accept | findings 2, 4 |
| `MemoryC` | accept | finding 2 |
| `MemoryColsC` | accept | finding 2 |
| `Closure3C` | accept | findings 2, 3, 5 |
| `FlushesArithC` | accept | finding 4 |
| `TablesFlushesBudget` | accept as a placeholder | finding 1 |

## Answers to the questions weighed

### Truth and two-sidedness against the listing and the Model

True and two-sided for all seven. Every Model function is total, so there is no `none` side; each post is the exact value.

- **`state_derived`** (`StateDerived.s`): push side `[constant(1), npc, nfp]` in a 72-byte buffer (instructions 54 to 62), pull side `[constant(1), col(0, 0), col(1, 0)]` (96 to 122), which is `FlushesRust.stateDerived f 0 1 npc nfp` (`Model/Layout.lean:315`). `stateDerivedP` is the four inline allocations, two `col`s and the two pushes.
- **`counted`** (`Counted.s`): concat, drop of the counter by its capacities (36 to 74), `col(count, 0)`, concat, drop of that `col`, then the two pushes (130 to 161). It matches `FlushesRust.counted` and `countedP` term for term. `ConcatPre` (`Layout/Defs.lean:128`) is met by `CountedPre` at both calls (`own = []`, `SrcH`, blocks in use).
- **`bytecode`**: the operands' header is read once into `s10`, `s11`, `s9` (56, 72, 73) and never again. The inline concat is one allocation of `24 (len + 1)` and two `spec_extend`s at exact capacity, which is `concatP [[head], operands]`.
- **`memory`, `memory_cols`**: as the defence says. `bgeu 1, len` at `MemoryCols.s:33` is `memoryColsP`'s `2 ≤ cols.length`. `DataWords` suffices for the loads: `WindowsH.data_ok` gives alignment and the window (`Hash/KeccakF/Cut.lean:456`). `Tables/Cut.lean:141-148` (`Fx.dK`, `d7`, `dV3`, `d5`, `d6`, `d7'`) carries the six slices.
- **Closure 3**: I traced all eight tag combinations of `e`, `o`, `missing` through instructions 14 to 75. Each reaches the Model's branch. A `None` payload is copied into `s1` or `s2` but used only under a set `isSome` flag.
- **`flushes_arith`**: nine `col`, three `prod`, seven `add_scaled`, one each of `state_derived`, `bytecode`, `memory`, two `memory_cols`, thirteen inline allocations, in `flushesArith_eq`'s order.
- **Ports.** Lean and Python peaks agree at the nine points I evaluated (`Chk.lean`): `stateDerivedP 0 0 = 528`, `closure3P` at five option shapes (40, 56, 376, 232, 304), `flushesArithP` (8032, 8248), and one each of `countedP` (1016), `memoryColsP` (1176), `bytecodeP` (2208).

### `FlushesPost`'s `b ∈ own` disjunct

Sound, and it cannot make a caller take an aliased block for a fresh one.

- A block the caller still holds is in `live` and not in `own`. The disjunct excludes exactly those from `bufs`, as `Hole` values. Overlap without equality is excluded because `live'` is the live set of an `AllocAt` (pairwise disjoint, `canon_nodup` at `ProofF/Heap/Step.lean:165`).
- From `live'.Nodup` and `live' ~ bufs ++ live.diff own`, `bufs` is duplicate free and disjoint from `live.diff own`, hence from `kept`. So `bs` is duplicate free exactly when the caller's `kept` is.
- The disjunct is needed for a second reason the defence does not give, and the commoner one: a push that does not regrow leaves the old buffer in place, and that buffer is in `own` and in `live` (finding 8).
- I replayed T8 (`CA0` to `CC0`, `Tables/Cut.lean:330-345`) by hand. `Base.heap`'s invariant (`∀ b ∈ B, b ∉ live ∧ b.stop ≤ τ + D`) is re-established for a `bufs` block in both cases: not in `lv` gives the bound from `PostRel`; in `own` gives it from the old invariant, since `own ⊆ B`.

### `pushP`, the grow policy, `D = P`, capacities

- `pushP n = alignSize (24 * max (2 n) 4)` is `GrowOneSpecT`'s new capacity `max (2 cap) 4` (`Alloc/Hyps.lean:351`) at `cap = n`, the only case in which `counted` (132, 148) and `state_derived` (123, 137) call `grow_one`. With `cap > len` nothing is allocated. `P` is an upper bound in both cases, which is all `HeapStop` and `PostRel` need.
- `D = P` is right for the reason given for `TablesC`: with frees not credited, the only provable bound on a new block's end is `τ` plus the charge.
- No capacity is pinned. This takes the second alternative of the growth rule (charge a regrowth per call). It is consistent: no `P` here reads a capacity, the next call's `Pre` needs only `FlushesAtH`, and no caller pushes onto a `Form` that closure 3 returns or onto a `Flushes` that `flushes_arith` returns (they are borrowed, moved or dropped by the capacity in memory).
- `grow_one`'s `CapacityOverflow` is excluded on the soundness path by the heap bound on the old buffer, not by a `Fail`.

### `OptMemH` against `OptUsizeAtH`

Identical. `example : @OptMemH = @Tables.OptUsizeAtH := by funext m a o; cases o <;> rfl` checks (`Chk.lean`).

### Freeze conditions

- **m1.** `sim_tables_budget.py` rerun gives 137,248 against 262,144, with the per-callee table of the defence. Its call counts match the map (4, 26, 4, 1, 6, 52, 2). See finding 1.
- **m3.** Met. `OptRegH none` and `OptMemH none` constrain the tag only; `Closure3Post` and `closure3P` mention `e`, `o`, `missing` as options. `SideSlots` and `LaneTabs` (`Cut.lean:228-250`) give exactly `LimbEnvH`'s chain (`sp + 0x30` to `sp + 0x568` to `lanes`; `sp + 0x580`; `sp + 0x60`). `kLimbs` (`Cut.lean:84`) is `Closure3Post`'s expression verbatim.
- **m4.** Met. Each listing has one `halt`, reached only from a failed inline allocation. The one other panic site, `bytecode`'s `CapacityOverflow` (instruction 70), compares `len + 1` with the data word at `0xa0000388`, which is `0x0555555555555555`; a non-empty operands buffer is a live heap block, so `len < 2^27`. See finding 4.

### Do the contracts give the tables parts what the cuts need?

Yes at the three sites I replayed.

- **T1 to `C60`** (`state_derived` on `Flushes::default()`): `own = []`, `ebs = []`, `nbs`, `fbs` the two fresh `col`s. The post gives `FlushesAtH … kf0 bs`, and `kf0 = stateStep {} 0 1` unfolds to it.
- **T6 to `CV`** (closure 3 twice): above, under m3.
- **T8 to `CC0`** (`counted` with the prefix at `sp + 0x538`, the values at `sp + 0x508`): `FlushesArgH` follows from `FlushesAtH` and `lv.Nodup`; `kfCell_succ` (`Cut.lean:107`) is the post's value; the prefix and values survive because they are not owned and `Out` is `sp + 0x4c0 .. 0x4f0`.

Two bridges are needed at every method site and exist nowhere yet (finding 6).

### WFcommon

| rule | status |
| --- | --- |
| exact, two-sided posts; `Fail` | total Model functions; no `Fail` |
| `stop` hook | `stop_exact` with `fail = False` in all seven |
| written regions owned or `DstOk` | the header and the slots are `Out` under `HdrH`; pushed elements go into owned or new buffers |
| empty buffers | `flushesBufs` is `oldBlocks`; `SrcH` for the suffix; `1 ≤ cols.length` only for the static slice |
| alignment, off the free heap and the allocator's static | every pointer the code loads through is under `HdrH` or `DataWords` |
| bottom-tested loops | every drop loop is guarded by `beqz len` |
| capacity pinned, or a regrowth per call | the second, consistently |
| chaining | the header stays at `a0`; the post names the blocks; finding 6 |
| every conjunct checked, every path reached | findings 2, 3 |
| `own.Nodup` | asked by the five that free |
| `KeptH` is not a window | `HdrH`'s stack disjunct carries the bound |
| Rust-only panics | none reachable; finding 4 |
| written slots apart from restated regions (rule 16) | holds by read-before-write, not by a `Pre` conjunct; the required random-state placement was not run; finding 2 |
| liveness | not applicable (no cut here) |
| separable by theorem (rule 18) | the contracts carry no budget fact; finding 1 |

## Findings

### 1 (minor). `TablesFlushesBudget` is not an obligation about `tables`, and the 137,248 exists only in Python

- **Where:** `Flushes/Defs.lean:407-411`; `Tables/Parts.lean:390-403`.
- **Scenario:** `TablesFlushesBudget inline charges` is `inline + charges.sum ≤ tablesP` for free `inline` and `charges`. It names no call list, so nothing in Lean says the frozen peaks fit. The inequality the composition really takes is `total Q ≤ tablesP` in `TotalOfPartsGoal`, with `Q : Charges` still uninstantiated, and the two are unrelated. If the Lean charges (`cT*`, `asP`, the L2 peaks at the cuts' shapes) sum differently from the simulator's model, L4 learns it last. The docstring's "the soundness path does not use it" is also not how the parts are wired: `total_of_parts` needs `total Q ≤ tablesP` to conclude `TablesC` at all.
- **Fix:** define the instantiated `Charges` from the frozen peaks (`c8 c := alignSize 40 + colP + countedP (2 + c) (2 + c) … (kLimbs 0 c)`, and so on) and state `total tablesCharges ≤ tablesP` as the named obligation, in its own module so rule 18's later cut can delete it; drop or redefine `TablesFlushesBudget` as that. It is cheap: `decide +kernel` proves `flushesArithP 0 false = 8032`, `flushesArithP 1 true = 8248` and `closure3P (some 1) (some 2) = 376` in under three seconds together (`Chk2.lean`), Model forms included. The margin (1.9) makes a failure unlikely.

### 2 (minor). Rule 16's adversarial placement was not fuzzed; the contracts hold by instruction order

- **Where:** `fuzz_flushes.py:101-116` (mode `heap` moves only `a0`, into a fresh carved block); every `…Pre` in `Flushes/Defs.lean`.
- **Scenario:** no `Pre` separates the written header or slot from the argument headers, the borrowed slices or the borrowed blocks (`pbs`, `sbs`, `vbs` are not under `KeptB`), unlike `AddScaledPre` and `SpecExtendPre`. Overlaps are satisfiable: a `Flushes` header in the slack of a suffix term buffer, or `a3 = a0` in `bytecode` with both vectors empty at capacity 0. A re-read after the header write would make the post false there. None exists: `counted` and `state_derived` write the header only after their last argument read (`Counted.s` 130 on, `StateDerived.s` 112 on); `bytecode` keeps the operands' header in registers; `memory` and `memory_cols` read only their own frames and their own blocks after the inner call; closure 3 reads its environment at 17 to 44 and 69, before any call or store through `s0`. So the contracts are true and their proofs need no apartness.
- **Fix:** no statement change. Add to the defence the read-before-write argument per function, and a mode that places `a0` on, or next to, each argument region where `Pre` allows it. The heap disjunct of `HdrH` for argument headers (`npc`, `counter`, `address`, `values`, the operands' header, closure 3's environment) is used by no caller and never exercised; either fuzz it or say it is unused generality.

### 3 (minor). Closure 3's stop never fired

- **Where:** `run_flushes_full_2104.log` ("Closure3C: 8085 calls (0 in flight at the stop)"); `fuzz_flushes.py:142`.
- **Scenario:** the gap is uniform up to 16 KiB and `closure3P ≤ 376`, so none of the 54 stops is inside closure 3 (and one is inside `state_derived`). Its `halt` path and its callees' stops (`col`, `prod`, `add_scaled`) have no visit, against the "every path needs a state that reaches it" rule.
- **Fix:** draw the gap from `[0, P + 64]` of the targeted call and rerun `full` and `fl-stop-loose`.

### 4 (minor). Environment facts the image theorems will need are not recorded

- **Where:** `status.md` rows 114 and 117; defence sections 3 and 7.
- **Scenario:** `bytecode`'s overflow guard loads `d_c8_d6dfd6bc` (`0x0555555555555555`); `flushes_arith` passes `VA` and `VB` (`d_c16_1f281a4e`, `d_c16_493630ab`: `[5, 6]` at `0xa0000400`, `[7, 8]` at `0xa00003f0`) to `MemoryColsC`, whose `Pre` wants `DataWords`. Neither contract can state them (they are facts of `env`), so they become hypotheses of `total_image`.
- **Fix:** name the three `DataWords` facts in the defence and put them in the rows' `open` column when the theorems land. No statement change.

### 5 (minor). `OptMemH` duplicates `OptUsizeAtH`

- **Where:** `Flushes/Defs.lean:348`; `Tables/Cut.lean:222`.
- **Fix:** they are equal by `cases o <;> rfl`. Until one copy moves to `Shared`, T6 needs that one-line bridge; put it in `Tables/Lemmas.lean`.

### 6 (minor). The bridges from a cut to `Pre` and from `FlushesPost` to the next cut are missing

- **Where:** `Flushes/Defs.lean:65-90`.
- **Scenario:** fifteen parts call a method. Each needs (a) `FlushesAtH m a f bs → ∃ ebs, bs.Perm (flushesBufs m a.toNat ++ ebs)` with `KeptB` from `bs ⊆ lv`, `lv.Nodup` and the header's place, and (b) from `FlushesPost` and `live'.Nodup`: `bufs.Nodup`, `bufs` disjoint from `live.diff own`, and the `Base.heap` invariant for `bs`. Without shared lemmas each part reproves them, or copies a helper.
- **Fix:** ship both with the contracts (`Layout/Flushes/Lemmas.lean`), as the empty-buffer rule asks of every representation built from a `Vec`.

### 7 (minor). Aliased kept blocks are admitted

- **Where:** `StateDerivedPre` (`Defs.lean:203`), `FlushesArgH` (`Defs.lean:78`).
- **Scenario:** nothing asks `ebs`, `nbs`, `fbs` duplicate free or mutually disjoint (`a1 = a2` is allowed). The contract stays true: nothing kept is freed, and the post lists the duplicates. A caller gets `bs.Nodup` only from its own invariant, which `Base` provides. Defence section 11.2 calls this double counting; it is consistent double counting.
- **Fix:** none needed; say so in the defence.

### 8 (minor, doc). The reason given for `b ∈ own` is incomplete

- **Where:** `Flushes/Defs.lean:83-85`; defence sections 0 and 11.1.
- **Fix:** add the no-regrowth case: the old `push` or `pull` buffer stays, and it is owned and in `live`. That case occurs on most calls.

### 9 (minor). Perturbed coverage is thin for some contracts

- **Where:** `fuzz_flushes.py:147-174`.
- **Scenario:** mode `shape` does nothing for `state_derived`, and only the count for `memory`. Each contract is the perturbed target 19 to 39 times a mode. Shapes the image never passes (an empty `Form` as counter or address, a counter with spare capacity, `push` and `pull` of different lengths) are reached by no run. The paths are the shared drop and push templates, so I do not expect a defect.
- **Fix:** optional: a few unit-constructed states for those shapes.

## Defence against the code

No drift beyond findings 1, 7 and 8. The numbers in sections 8 and 10 match the logs (five honest runs, 0 failures; twelve mutations, each caught; 54 stops in `full`). Every `Pre` and `Post` quoted in the defence is the text of `Defs.lean`.

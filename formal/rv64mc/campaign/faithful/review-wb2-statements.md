# Review of wave B2's frozen statements (round 1)

Worktree `/home/devops/leanEthereum/leanVM-t12`, branch `formal/rv64mc-faithful-wb2`, commits `1042ed683f`, `f7a78764c2`, `d007720d4c`, `c71acd356c` on base `572240e4df`. Statements only. No B2 defence exists in the tree (`campaign/faithful/` has only `wb1-defence.md` and `wb1b-defence.md`), so the claims checked are the commit messages', the module docstrings' and the author's five notes.

**Verdict: not clean. Two contracts are false as frozen (`TableSumcheckC`, `BusLayoutC`), each for a missing window fact on a pointer the code loads through. Both fixes are one conjunct per pointer and hold at every call site. The other eight contracts are faithful, two-sided and usable. A second round is needed on the two changed statements only.**

Severity scale used here: **critical** = the statement is false or unusable as frozen and must change before any proof starts; **major** = the statement stands, but a claim about it is wrong or an obligation it creates is not recorded anywhere; **nit** = the rest.

## What was checked, and how

- Every contract read against `crates/verifier/src/bus.rs`, `bytecode.rs`, `layout.rs`, `multilinear.rs`, against `Rv64mc/Model/Bus.lean`, `Bytecode.lean`, `Layout.lean`, `Multilinear.lean`, and against the disassembly of `out/genF.elf` (`llvm-objdump -d`, all ten functions read in full: `0x800045f0`, `0x80003f3c`, `0x800176a4`, `0x80004f04`, `0x8002b5bc`, `0x8000170c`, `0x80001db8`, `0x80001c80`, `0x8000d90c`, `0x8001798c`).
- `Bus/Pending.lean` compared with its sources by script (`wb2s/cmp.py`), docstrings included.
- Three kernel-checked lemmas for the two critical findings (`wb2s/ChkA.lean`, `ChkB.lean`, `ChkC.lean`), elaborated read-only against the worktree's built `.olean`s (`lean` called directly with `LEAN_PATH`, no `lake`, through `lean-slot.sh --timeout 600`), each rc 0 with axioms `[propext, Classical.choice, Quot.sound]` or fewer. `wb2s/T1.lean` imports all eight `Defs` modules (rc 0) and checks two Model facts.
- The rodata words the code indexes, read from the ELF: `TABLE_WIDTHS = [13, 13, 7, 14, 14, 92]`, `N_CONSTRAINTS = [0, 0, 0, 0, 2, 0]`, the `vec![None; n]` capacity bound `0x0555555555555555 = (2^63 - 1) / 24`. They match the Model and `Pre`.
- Not done: no fuzzer was rerun; no full machine run was kernel-checked (the checks below show `Pre` satisfiable at a state where the next load is outside every window, they do not step the image); nothing was built in the worktree. Five untracked files appeared in the worktree during the review (`ProofF/Bus/VerifyBusBalance/`, `capture_b2_cuts.py`, `bus_b2_cuts.py`, `vbb_model.py`, `vbb_read.py`): another agent's, not reviewed, not touched.

All paths below starting with `wb2s/` are under `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/wb2s/`.

## Verdict per contract

| contract | faithful | two-sided, exact stop | non-vacuous, usable | verdict |
| --- | --- | --- | --- | --- |
| `FromElemFormC` | yes | yes (`HeapStop` only) | yes | **pass** |
| `FromElemFormsC` | yes | yes | yes | **pass** |
| `BusLayoutC` | post yes | yes | `Pre` lets the blocks lie outside every window | **fail, R1-2 (critical)** |
| `FrameworkC` | yes | yes, `Fail` is the Model's `none` exactly | yes | **pass** |
| `SelectorsC` | yes | yes | yes; one obligation for B4 (R1-5) | **pass** |
| `DropVecColumnClaimC` | yes | never stops | yes | **pass** |
| `DropBusLayoutC` | yes | never stops | yes | **pass** |
| `DropSidesC` | yes | never stops | yes | **pass** |
| `EvaluateC` | yes | yes, `EvaluateFail` is exactly the code's one `panic_bounds_check` | yes; one Model lemma owed (R1-4) | **pass** (doc nit R1-8) |
| `TableSumcheckC` | post, `Fail` and `P` yes | yes | `Pre` lets the tables, the bus forms and the stack words lie outside every window; functional post not fuzzed | **fail, R1-1 (critical), R1-3 (major)** |

## Findings

### R1-1 (critical) `TableSumcheckC` is false as frozen: three pointers it loads through have no window fact

**Where.** `Bus/TableSumcheck/Defs.lean`, `TableSumcheckPre`.

**Issue.** `HoldsTH` obliges every load to lie in a window (`WinOk`, `Core/HoldsT.lean`: "a pointer it is passed needs its window and alignment facts in the function's `Pre`"). `Pre` gives them for the heights (`UsizeSliceH`) and the three `E` slices (`ESliceH`), but not for:

1. **the tables**: only `x11 % 8 = 0` and `KeptH`. `KeptH` says the bytes are not in the callee's write set; any address at or above `sp`, or between the windows, satisfies it. The code loads each opcode word at `0x80018b1c`/`0x80018b30` (`ld a0, 0x0(s8)`, `s8 = tables + 0x48`) and `0x80018cec`.
2. **the bus forms' slice**: only `x15 % 8 = 0` and `KeptH`; `FormsAtH` speaks of `getMem` alone. The code loads each `Vec<Form>` header at `0x80018dcc`/`0x80018dd8`.
3. **the four stack words**: nothing bounds `x2 + 32 ≤ 0xc0000000`. `HoldsTH.pre` gives `top ≤ 0xc0000000` and `top % 16 = 0` only. The code loads them at `0x80017ae0` to `0x80017ae8` (`0x258`, `0x250`, `0x248(sp)` after `sp -= 0x240`) and `0x80017e48`. `TranscSlotPre`'s `DstOk` implies the bound only through its stack disjunct; its heap disjunct (transcript and slot inside a block in use, which `OffFree` allows) gives nothing.

**Evidence (kernel-checked, rc 0).**
- `wb2s/ChkB.lean`, `tableSumcheckPre_tables_outside_windows`: from any state meeting `Pre` with one table, `Pre` still holds with `x11 := 0xc0000000` once the opcode word is copied to `0xc0000048`, and `inWindow (0xc0000000 + 72) 8 = false`. Hypotheses: `x2 ≤ 0xc0000000`, `alloc.heap + statSize ≤ 0xc0000000`, `alloc.top ≤ 0x78000000` (all true of the real environment).
- Same file, `tableSumcheckPre_busForms_outside_windows`: the same for `x15 := 0xc0000000` with the three header words copied.
- `wb2s/ChkC.lean`, `tableSumcheckPre_stack_words_outside_windows`: from any state meeting `Pre` with every list empty whose transcript and slot lie in the heap and whose `Proof` lies below the stack limit, `Pre` holds at `x2 := 0xbffffff0` (16-aligned, at most `0xc0000000`) with the four stack words copied, and `inWindow (0xbffffff0 + 24) 8 = false`. With no heights the path from entry to `0x80017ae0` is 35 instructions with no call.

**Why the fuzz missed it.** `bus_b2.py`'s `pre` checks `kept` for the tables and the forms exactly as the Lean does, and every fixture passes them in a live block with the transcript on `walk`'s stack.

**Suggested fix.**
- tables: replace the `KeptH` disjunct by `tables = [] ∨ ReadAtH live (regs .x2) (regs .x11) (GenF.Layouts.Table.byteSize * tables.length)` (aligned, on the caller's stack or inside one block in use). This also gives what the callee asks: `ConstraintsC`'s `Pre` wants `ReadAtH live sp (table + 72) 8`, which `KeptH` plus `ReadOk` would not give (a table in the input region or the static data is kept and readable but is in neither place `ReadAtH` allows).
- bus forms: the same with `GenF.Layouts.Vec.byteSize * busForms.length`.
- stack words: add `(regs .x2).toNat + 32 ≤ 0xc0000000`.
- Mirror all three in `bus_b2.py`'s `pre`. All hold at `walk`'s call (`layout.tables` and `bus.forms` are heap buffers, the arguments are on `walk`'s frame).

### R1-2 (critical) `BusLayoutC` is false as frozen: the blocks' slice has no window fact

**Where.** `Bus/BusLayout/Defs.lean`, `BusLayoutPre` (`BlocksLogRowsAt` and `KeptH` for `x13`).

**Issue.** Same defect as R1-1 (1). The sibling contracts this one copies from pair `KeptH` with a window fact (`StackOffsetsPre`: `UsizeSliceH`; `EqAbovePre`: `ReadOk`; `SelectorsPre` in this very wave: `ReadOk` for the placements). `BusLayoutPre` has it for the framework sizes and drops it for the blocks. The code loads each `log_rows` at `0x80017768` (`ld a2, 0x0(s4)`, `s4 = blocks + 0x18`), after the sizes' allocation.

**Evidence (kernel-checked, rc 0).** `wb2s/ChkA.lean`, `busLayoutPre_blocks_outside_windows`: for every environment with `alloc.heap + statSize ≤ 0xc0000000` and `alloc.top ≤ 0x78000000`, every memory `m`, every live set and every 8-aligned `sp` with `sp + 56 ≤ 0xc0000000`, `BusLayoutPre env [] [b] live [] τ regs m` holds with `x13 = 0xc0000000` (`b.logRows` read off `m`), and `inWindow (x13 + 24) 8 = false`. With room for the 8-byte sizes buffer the run reaches the load.

**Suggested fix.** Add `bl = [] ∨ ReadOk env (regs .x2) (regs .x13) (GenF.Layouts.BusBlock.byteSize * bl.length)` (F3's convention), or use `ReadAtH`; mirror it in `bus_b2.py`. True at the three sites (the blocks are `layout.push`, `pull`, `count` buffers).

### R1-3 (major) `TableSumcheckC` is recorded as fuzzed, but its functional post is not checked (author's note 3)

**Where.** `contract-fuzz/contracts/bus_b2.py`, `TableSumcheckC.post` and `.stop`; `status.md` row 91; the commit message of `c71acd356c`.

**Issue.** The post check accepts any `Err` return (`if tag == Err: return None`), and on `Ok` checks only the row count, each prefix's length and that it is a prefix of the longest, and that a table's width equals the first width seen for that opcode (`WIDTH_SEEN`, self-referential, never compared with `TABLE_WIDTHS`). It does not check: that `Ok`/`Err` agrees with a reference (so the two-sided claim, `Err` exactly where the Model fails, the terminal check included, is unfuzzed), the evaluations' values, the point's values, or the transcript `t'`. `stop` is `Room` alone. The only mutation aimed at it is the row count (`b2-ts-rows`). There is no random-state mode. `WFcommon.md` section 5 defines "fuzzed" as the functional value checked against the reference.

**What does hold.** The generic harness does check the frame, the heap post, provenance, `D` and `P` on the 23 calls. I read all 1,573 instructions against `tableSumcheckRust` and found no disagreement in the post, in `Fail`'s three parts or in `P`. The callees' contracts are T's, cleared.

**Suggested fix (cheap).** In `post`: evaluations of row `k` equal to the proof stream's words at the cursor the rows start from (the transcript's `stream_offset` before and after pins it), the cursor advanced by the sum of the widths plus the sumcheck's reads, widths compared with `[13, 13, 7, 14, 14, 92]`; an `Err` return accepted only where a reference says so (the flipped fixtures give `TableSumcheckTerminal`; one truncated fixture drives a row's `next_scalars` `Err` and its clean-up path, the only exit that frees a partial row). Until then record the row as `frozen`, not `fuzzed`.

### R1-4 (major) The three Rust-only `Fail`s are sound, but each puts a Model lemma on `walk` that is stated nowhere (author's note 1)

**Where.** `EvaluateFail`; `termsFail`'s first and third disjuncts (`JUMP`'s column index, a form's column index).

**Is it sound to state them as `Fail`?** Yes. The contract is a statement about the binary: it returns only where no panic occurs (`Post` carries `¬ Fail`) and stops only without room or at `Fail`. Each of the three is exactly the code's panic condition: `EvaluateFail` is the one `panic_bounds_check` of `Bytecode::evaluate` (`0x8000e35c`: `lhu` position against the low table's length, over `min(blocks.len, high.len)` blocks, with no other exit from the loops); the `JUMP` case is `ConstraintsC`'s `Fail` and the form case `FormEvalC`'s `FormFail` (B1, closed), reached for every table of the zip since the terminal's loop has no early exit. Nothing else needs the Model to fail there. `WFcommon.md` section 3's wording ("every frozen `Fail` must be the Model's failure") is not met to the letter, as it already was not for B1's `FormFail` and `ConstraintsFail`; the docstrings here say so honestly ("where the Model's `getD` falls back").

**Does the end theorem go through?** Only with three lemmas, because `BoolVerdict` allows exit code 2 only on input that does not decode and `CompleteVerdict` needs a return wherever the Model accepts. All three are true, so none of the panics is reachable on a decodable input:
1. `newRust words = some bc → ¬ EvaluateFail bc pt`: a position is an index into a chunk of at most `min(2^14, bc.len)` words, and `SizeOk` makes that `2^lowLog`. `Model/Bytecode.lean` has `blockMembersRust_perm` and `chunksW_single` to build on, but no such lemma.
2. `(TM.nextScalars n).run t = some (vs, t') → vs.length = n` with `tableWidthsRust.getD 4 0 = 14` (checked in `wb2s/T1.lean`): `JUMP`'s row has 14 columns, never at most 13.
3. Every monomial index of `verifyBusBalanceRust`'s `forms[k]` is below `tablesRust[k].width`, for a layout `buildLayoutRust` made: the blocks' coordinates are `tablesRust`' flushes and `col(local, 0)` of the count columns (a closed fact, decidable), `addScaledRust` adds no index, and `owner = opcode = k`.

**Suggested fix.** No statement change. State the three lemmas now (statement only) in a faithful Model module, list them in `status.md` under rows 90 and 91 as what `walk` discharges, and amend `WFcommon.md` section 3's rule to allow a Rust-only `Fail` that names the Model lemma excluding it at the real call.

### R1-5 (major, for B4; no change to B2) `eq_above`'s panic can only be excluded by B4's `Pre`, and the map does not list it

**Where.** `SelectorsPre`'s last conjunct, `∀ pl ∈ pls, pl.variableCount ≤ pt.length`; `maps/verify_bus_balance.md` section 8, finding 3.

**Issue.** `verify_bus_balance` calls closure 3 on the pull and count layouts with `point` of the push depth. Where a pull or count block's `log_rows` exceeds the push depth, `eq_above` panics (`&point[variables..]`) and the Model returns `some 1`. `SelectorsC` is a `ContractTH` with the condition in `Pre`, so B4 cannot take this panic as a `Fail` (outside `Pre` the contract says nothing, not even that the run stops): B4's own `Pre` must imply it. The map's list of Rust-only panics omits it. It is true of `build_layout`'s layouts (every table has a push block of the same `log_rows`, and the framework sizes are shared), so `walk` can discharge it.

**Suggested fix.** Add the panic to the map's finding 3 with "`Pre` only".

### R1-6 (nit) `termsFail`'s second disjunct is dead

`(x.1.1.constraints x.1.2.2).length ≠ x.1.1.nConstraints` never holds: `(t.constraints cols).length = t.nConstraints` for every `t` and `cols` (kernel-checked in `wb2s/T1.lean`), and under `Pre` the powers' slice has exactly `nConstraints` elements. The docstring lists "`dot`'s length assertions (the constraints against `n_constraints` powers)" among the panics; that one cannot fire. Drop the disjunct or say it is vacuous.

### R1-7 (nit) Two conventions for the live set

`BusLayoutPost`, `FrameworkPost`, `SelectorsPost`, `FromElemFormPost` state `live' = …`; `FromElemFormsPost` (`FreshBufs`), `TableSumcheckPost` and every T contract state `live'.Perm …`. `BusLayoutC`'s proof composes `StackOffsetsC` (a `Perm`) and two frees into an equality, which needs `Canon.perm` (`Rv64mc/Heap/BlockMembers/Run.lean:75`; it exists, so the statement is provable). `Perm` everywhere would save B4 a conversion per call.

### R1-8 (nit) Docstrings and redundant conjuncts

- `EvaluateC`: "the slot ... written last" is wrong: `Ok` is stored at `0x8000e3e0` to `0x8000e3e8`, before both tables are freed (`0x8000e40c`, `0x8000e438`). `table_sumcheck` likewise writes the slot before its frees on every exit. Harmless (`SlotH`, `OffFree`: a free writes only inside the freed block).
- The slot and element apartness in `FromElemFormPre`, `FromElemFormsPre`, `SelectorsPre` and `FrameworkPre` is not needed by the code (each reads its input before it stores the header); `b.addr % 8 = 0` beside `b ∈ live` is implied by `HeapPre`. Both hold at the sites.
- `Pending.lean`: base drift only in spelling. At L's `bbac9f0243`, `UsizeVecAtH` and `U64VecAtH` are over the literal `8`; this base spells it `usizeBytes` and `GenF.Layouts.K.byteSize`. Same propositions.

## The author's notes

1. **Rust-only `Fail`s.** Sound as stated, exact against the code, and unreachable at the real call, but only through three Model lemmas that do not exist yet (R1-4). No decodable input reaches them, so `BoolVerdict` is not at risk from these three.
2. **`TableSumcheckPre`'s layout facts.** All four are true at `walk`'s call and are facts of Model lists that `walk` can discharge: opcodes below 6 (`tables()` has opcodes 0 to 5); `heights.length ≤ tables.length` (`table_log_heights` is a zip with the six `TABLE_LOG_FLOORS`); `Σ nConstraints ≤ |cps|` (`constraint_powers` is `xi_powers.split_at(n_constraints)`, equality); `maxHeight ≤ |eqp|` (`equality_point` is `bus.point`, of the push depth, at least every height since every table has a push block). Each is exactly what excludes one bounds check: `N_CONSTRAINTS[opcode]`/`TABLE_WIDTHS[opcode]` (`0x80018cf4`, `0x80018b24`), `weights[index]` (`0x80018a04`), `constraint_powers[cursor..]` (`0x80018d0c`, `0x80018d14`), `equality_point[variable]` (`0x80017e4c`). `point[..height]` (`0x80018ac8`) needs no conjunct but does need the Model lemma that `TM.sumcheck`'s point has one coordinate per round. What `Pre` lacks is not a layout fact but the window facts of R1-1.
3. **The capture check.** Not enough to call the post fuzzed (R1-3). My reading of the code against the Model is the only check of the functional post so far.
4. **`P` loose, `D = P`.** Fine. A larger `P` only strengthens `Room`, which is the direction the stop needs (stop implies no room); `D` bounds the ends of new blocks and every allocation ends within `τ + P`. `tableSumcheckP` at `walk`'s shapes is a few kilobytes (`collectP 92 = 4032` dominates), so the over-charge of transients cannot threaten `walk`'s budget. The same holds of `busLayoutP` (three calls, no loop).
5. **`Bus/Pending.lean`.** Verbatim. All 54 copied definitions are identical, docstrings included, to their sources: 10 from `Shared/Repr/Layout.lean` at `bbac9f0243`, 19 from `Shared/Repr/Multilinear.lean` and `Shared/Contracts/Multilinear.lean` at `0cd273a88b`, 25 from T's six modules at `d1befeef4f` (`wb2s/cmp.py`, last column of its output names the source file for each). The shared definitions they rest on are the same in this base up to the spelling in R1-8.

## Checks that passed, worth recording

- **Loop shapes.** Every bottom-tested loop is behind a nonzero guard: `bus_layout`'s three (`0x80017750`, `0x800177bc`), both `from_elem`s, `from_iter` (`0x8002b600`), the drops, `evaluate`'s three, `table_sumcheck`'s fills (`n ≥ 2`, `tables.len ≠ 1`), reversal, weights, rows and terminal.
- **Layouts.** `Placement` `(0, 8)`, `BusLayout` `(framework 0, tables 24, depth 48)`, `BusBlock.log_rows = 24`, `Table.opcode = 72`, `ColumnClaim.point = 0`, the `Side` tuples at `16 + 80 k` with the `Vec<E>` first, `Transcript.checked = 352`, the row `(0, 24)` of 48 bytes: all as the code uses them.
- **`FrameworkFail`.** `frameworkRust = none` iff `weights` has fewer than five elements, which is exactly the two `slice_index_fail`s (`0x80004fa0`, `0x80004fe4`, `0x80005064`); `memory[0]`, `memory[1]` (`0x80004ff4`, `0x80004ff8`) are excluded by `2 ≤ mem.length`.
- **`DropSidesC`.** The loop runs until the cursor equals the end exactly, so `start ≤ end` is needed and given; `end ≤ 3` keeps the reads inside `HdrAtN`'s 256 bytes.
- **`capacity_overflow`s.** `from_iter`'s (`0x8002b5f4`) fires only at `16 |pls| > isize::MAX - 7`, where there is no room; `bus_layout`'s and `table_sumcheck`'s are excluded by the byte-count conjuncts.
- **`rows.push`'s `grow_one`** (`0x80018bbc`) is unreachable: the buffer has capacity `tables.len` and the loop runs `min(tables.len, heights.len)` times.
- **Callee preconditions** of `SumcheckC`, `NextScalarsC`, `EqKernelC`, `EqAboveC`, `StackOffsetsC`, `DotC`, `FormEvalC` follow from the callers' `Pre` here (with the monotonicity of `KeptH`, `OffFree` and `ESliceH` in the live set and the stack pointer); `ConstraintsC`'s does once R1-1's `ReadAtH` is in.

# Adversarial review of pilot P0 (the heap framework on the faithful image's machine code)

Reviewed: `leanVM-t11`, branch `formal/rv64mc-faithful`, diff `fed3d90d3..e9168cb80` (68 files, 14,055 insertions), the brief, `p0-defence.md`, `pilot-costs.md`, `heap-framework.md` and the earlier reviews. The worktree was not edited. My scratch work is in `scratchpad/review/p0/` (`genF.dis`: the image's disassembly; `fuzz/`: an RV64IM emulator, a Python port of `Llff.lean`, and a contract fuzzer). Nothing is left running.

## Verdict

**No critical finding. The pilot's proofs are sound as far as I can check, and none of the hypothesis contracts is refuted. Not clean: four major findings, all about what the pilot shows for phase P, none about unsoundness.**

- The model differs from linked_list_allocator 0.10.6 only at the point the pilot found. I re-read every path of the Rust and of the image's machine code.
- I tried to refute every allocator hypothesis the way `DeallocateCex` did, by running the image's machine code against the model on about 390,000 random states that meet each precondition. None failed. With `bottom + 8` allowed, the fuzzer finds the pilot's counterexample and nothing else.
- The majors: `collect_ok` exports too little for the budget composition (R1-1); no machine proof exercises `HeapStop` or the 5.4 contract shapes (R1-2); the cost projection is probably low by a factor of 2 to 4 (R1-3); `deallocate`'s own proof is blocked by a kernel rejection, and everything rests on it (R1-4).

## 1. The model's fidelity

**Rust source against `Llff.lean`.** Read against `~/.cargo/registry/.../linked_list_allocator-0.10.6/src/{hole,lib}.rs` and `guest/src/main.rs`:

- `split_current`, `allocate_first_fit`, `align_layout`, `check_merge_top`, `check_merge_bottom`, `try_insert_after`, `try_merge_next_n` (a merge does not advance; `check_merge_top` only where no next remains; none after the last counted step), the empty-list path of `deallocate`, `Heap::allocate_first_fit`, `Heap::deallocate` and the default `realloc` all match the model.
- The one difference is `try_insert_back`: `check_merge_bottom`'s result is bound in an inner block, and the cursor returned holds the outer `node`. It matters only for a node below `bottom + 16` other than `bottom` itself, which with 8-aligned blocks is exactly `bottom + 8`, and only in front of the first hole. The empty-list path shadows correctly, so the model is exact there even at `bottom + 8`.
- So `DeallocPreC`'s added conjunct `ptr = bottom ∨ bottom + 16 ≤ ptr` is the exact exclusion, not an over-approximation.

**Machine code against the Rust.** I traced `HoleList::deallocate` (`0x800009a4`) instruction by instruction: label `0x80000a1c` stores `t0` (the merged node) into `first.next` but jumps to the merge loop with `a4` still the freed pointer. Every other path is the Rust's. `finish_grow`, `__rust_alloc`, `grow_one` and `do_reserve_and_handle` are discussed in section 2.

**Do H0/F1's results still hold for the real code?** Yes.
- `Canon.addr_ne` excludes the case for every hole and every block in use, from `cover` and the 16-byte minimum.
- `sortLoop_hi`, `sortLoop_some` and `sortLoop_vtop` take `Canon l (x :: E)`: both frees of a pass are of blocks in use. `blockMembersT`'s trace frees only blocks its `env` names, which `run_spec` keeps in the live set. `grealloc` frees the old block after an allocation that keeps `Canon`.
- On the machine side, every use of `DeallocSpecTC` discharges the conjunct from `Canon`: `deallocPreC_of_allocAt` (`Drop/.../State.lean:127`, `RingSwitch/Defs.lean:114`) and `addr_ne` directly (`BytecodeNew/Free.lean:141`, `:356`, `Group.lean:89`).
- `room_le_heap` and `Budget.lean` are arithmetic and unaffected.

**Why the earlier differential test missed it.** `scratchpad/review/h0/diff/src/main.rs` frees only blocks the crate handed out, so it only visits states reachable from `init`. No reachable state has a block at `bottom + 8`. The divergence lives in the unreachable states that `DeallocSpecT` quantified over (`HolesOk` asks for disjoint holes, not `Canon`). The test also compared addresses and `used`, not hole lists.

**Extended, in three links** (`scratchpad/review/p0/fuzz/`):

| link | cases | result |
| --- | --- | --- |
| Python port of `Llff.lean` against the real crate's traces (`h0/diff/t8.txt`, `t64.txt`) | 320,800 operations | 0 mismatches |
| Python port against the head's `Llff.lean` (`lake env lean --run Check.lean`), on random non-canonical hole lists: unsorted, frees at `bottom + 8`, overlapping frees, alignments up to 64 | 60,000 | identical output |
| the image's `deallocate`, emulated, against the model, on `HolesOk` lists (30% unsorted) with `DeallocPreC` | 120,000 | 0 failures: hole list, `a0`, `a1`, write set within `DeallocW` |
| the same with `bottom + 8` allowed | 30,300 | 31 failures, every one at `ptr = bottom + 8` in front of the first hole |
| the image's `allocate_first_fit` against `firstFit` and `AffW` | 40,000 | 0 failures |

## 2. The hypotheses

Method: an RV64IM emulator over `out/genF.elf` (sha256 `8174ecc2...`, the image's), entered at each function with random caller-saved and callee-saved registers, run to the return or the halting `ECALL`. Checked per run: the postcondition's memory and registers, the stop exactly where the model fails, the ABI's registers, and every doubleword written inside the contract's write set. Heap states are random `Canon` tilings, including a block in use up to `top` or to 16 or 24 bytes below it, so allocations fail often.

| hypothesis | read against the code | fuzzed | result |
| --- | --- | --- | --- |
| `DeallocSpecTC` | every path (section 1) | 120,000 | not refuted |
| `RustAllocSpecT` | `aff(sp+8, ALLOCATOR+8, align, size)`, `halt` on `align = 0`, `used +=` | 40,000 (28,370 succeed, 11,630 abort) | not refuted |
| `FinishGrowSpecT` | overflow test is `mulhu ≠ 0 ∨ 2^63 - align < size * cap`, which is `GrowOvf`; no `pad_to_align`; `Err` writes tag 1 and word 0; copy of `a5 * a1` bytes; the two `used` updates | about 66,700 (overflow, fresh, realloc, abort) | not refuted |
| `GrowSpecT` as `GrowOneSpecT` | all eight instances load `(align, size)` constants (2,2), (8,8), (8,16), (8,24), (8,32), (8,40), (8,48), (8,80) and the minimum 4; no `cap + 1` check | 40,000 over the eight, header on the stack and inside a block in use | not refuted |
| `DoReserveSpecT` | alignment constant 8 (`a4` set in the code), minimum constant 4 for every `a3`, `len + additional` wrap to `handle_error(0)` | 80,000, element sizes 1 to `2^33`, wrapping `len + additional` | not refuted |
| `MemcpyH`, `MemsetH` | | 2,000 each, lengths 0 to 1,000 | not refuted (bytes, and no doubleword written outside `[dst, dst + n)` and the stack) |
| `HaltH` | `li a0, 2; li t0, 0; ecall` | | true by reading |
| `AbortsH` (not in the defence's list) | `panic`, `panic_fmt`, `unwrap_failed`, `panic_bounds_check` are each a jump to `halt` | | true by reading |
| `MulSpecT` | `E::mul` takes four registers, calls `clmul` three times, touches no memory but its frame | | plausible |
| `EvalSpecT`, `GrindH`, `DuplexH` | parametric in `EvalArg` and `Tr`; posts are safety only | | not checkable as stated; see R1-2 |

Three points I expected to break and did not:
- `DoReserveSpecT` quantifies over every element size `a3`, and `min_non_zero_cap` depends on the size in the source. The image has the minimum folded to 4, so the contract holds at sizes 1 and above 1024 too.
- `GrowSpecT` allows `sz` not a multiple of `al`. `finish_grow` in the image does not pad the element size, so the model's `sz * newCap` is the code's.
- `2 * cap` wraps in the code and not in the model. The precondition's old block in use bounds `cap`.

Limits: random testing, one environment (`alloc = AllocEnv.image`, stack at `0xbffff000`), no check of `Static` or the windows.

## Findings

### R1-1 (major). `collect_ok` exports too little for the budget, and its stop is not exact

- **Where:** `BytecodeNew/Collect.lean:714` to `726`; the header's lines 20 to 22 say so.
- **Issue:** the exit continuation is `∀ c h R M, Hd env sp M E (pairsOf ws ws.length) 0 c h R M → FrameW .. → ..`. `Hd` gives `AllocAt` for some `h`, `ps.length ≤ c` and `16 * c < 2^32`. It gives no bound on `h.list.hi`, no relation of `h` to the entry's allocator, and no `c = cap m`. The stop hypothesis is `r' .x10 = 2 → ..`, any abort.
- **Consequences:**
  - `sort_room` needs `h.list.hi ≤ τ` and `Room env.alloc τ (sortPeak ..)` at the sort's entry. Neither follows from `collect_ok`'s exit, so "no abort under `Room`" does not compose across collect then sort.
  - `blockBound`'s first term `32 cap(m) - 64` and `blockMembersT`'s `pushOps kPairs 16 8 0 0 m` have no machine counterpart. No machine statement of deliverable 4 mentions `blockBound`, `membersOps` or `PostRel`.
  - The defence's P0-6 reads as if the collect were exact ("exact on `galloc`", "exact on `growStep`"). Each call is; the lemma's interface drops it.
- **Fix:** export the trace (`run (pushOps kPairs 16 8 0 0 m) l env = some ..`, or `h.list.hi ≤ τ + 32 cap m - 64` with `c = cap m`), and make the stop `a0 = 2` only where the model step is `none`, as `pass_ok` and `sort_ok` do.

### R1-2 (major). No machine proof exercises `HeapStop` or the 5.4 contract shapes

- **Where:** `RingSwitch/Defs.lean:187` (`RsSpec`: `Stop := fun _ _ r' _ => r' .x10 = 2`), `StackedOpening/Eval.lean:55` (`EvalSpecT` with `AbortStop`), `RingSwitch/Defs.lean:65` (`GrindH`), `collect_ok`. `grep -rn "ContractH\b\|ContractTH\b" Rv64mcFaithful` finds uses only in `Hyps.lean`'s summaries and in docstrings.
- **Issue:** `MainDecodeSpecT` asks that a decodable input never aborts. Every pilot statement above `allocate_first_fit` that can abort, except the sort loop, allows `a0 = 2` unconditionally. So the stop shape deliverable 5 fixes is not the one deliverables 4 and 7 state, and `main` could not use `RsSpec` as written. The only whole-function heap contract proved is `drop_glue`, at `D = 0` with no stop.
- **Consequence:** the pilot does not test what it was for at this point: `Room` arithmetic at each allocation, `HeapPost.trans` across a loop of allocations with `D > 0`, `HeapStop` discharged from the caller's. Its cost is unmeasured (R1-3).
- **Fix:** before phase P, close one function with allocations in a loop under the 5.4 total shape, and fix `ContractH`'s `Pre` so it can name `own` (the defence's own item 2).

### R1-3 (major). The projection of 150 to 250 agent-hours is not supported; expect 2 to 4 times more

The arithmetic in `pilot-costs.md` checks (850 instructions, 9,900 lines, 26 s an instruction; 67k + 60k + 40k + 10k = 177k lines; 27 lines a minute). The inputs do not carry the conclusion:

- **The previous campaign's rate is ignored.** `Rv64mc/Proof` is 511,678 lines for 20,888 instructions: 24.5 lines an instruction. The composed estimate is 3.9, and the "upper bound" 11.6. At the old rate phase P is about 1.1M lines, 680 agent-hours at the pilot's 27 lines a minute.
- **The straight-code rate measures safety only.** `coef0` (116 instructions, 72 lines, the source of "0.6 lines an instruction") proves a frame and three saved cursors. It says nothing of the values the squaring kernel computes. `BoolVerdict` needs them, 17 chunks of inlined field arithmetic in `ring_switch` alone. "Functional posts double the work" is a guess, not a measurement.
- **Only two functions are closed**, of 79 and 122 instructions. No function over 122 instructions is composed from its parts, so the cost of cut invariants and of the whole-function theorem is unmeasured. `scope-faithful-image.md` records that the old campaign's 900-instruction functions did not fit a 3-hour box.
- **Deliverable 4 is 186 of 951 instructions**, and what is missing is the hard part: the grouping loop (vectors inside a heap buffer, a permuted live set), `block_members`' region, the loop over blocks, the entry.
- **Excluded:** review and fix rounds (which `REVIEW.md` says found a real defect in most waves), exact stops (R1-2), the unresolved `backT` (R1-4), and the `verify_execution` allowance re-derivation (`heap-framework.md` 4.2).
- **On cutting at 100 to 150 instructions:** it does fix the executor's cost (116 instructions in 4 s against 625 in 535 s), and that part of the claim stands. It moves the cost into the cut invariants, which the pilot measured only where they are trivial.

Tier A is probably affordable in the sense of hundreds, not thousands, of agent-hours. I would plan on 300 to 700 and re-measure after one function of 900 instructions or more is closed with functional post and exact stop.

### R1-4 (major). `deallocate` is not proved, and its proof is blocked

- **Where:** defence, "Not done": `backT` elaborates but the kernel rejects it with deep recursion; the walk loop, entry and main theorem are missing.
- **Issue:** `drop_glue`'s `total_image`, `pass_ok`, `sort_ok`, `pfree_ok` and both large-function parts are conditional on `DeallocSpecTC`. Section 2 says it is true of the image, so the risk is proof engineering, not vacuity. It is still the one obstacle the pilot hit that it did not get past, on a 166-instruction function.
- **Fix:** resolve it first in F2, before phase P builds on it, as the defence itself concludes.

### Nits

- **R1-5.** `StackedOpening/Defs.lean:57`'s local `DeallocSpecT` is a separate unproved hypothesis. Derive it from `DeallocSpecTC` as `deallocH_of_specTC` does for `ring_switch`.
- **R1-6.** `RustAllocSpecT`, `FinishGrowSpecT` and `GrowSpecT` hold only where `env.alloc = AllocEnv.image` (the code hard-codes `0xa0002008`). State them with that premise, as `MainDecodeSpecT` is, so no caller can instantiate a false one.
- **R1-7.** `pilot-costs.md` item 5 says four declarations exceed 200k heartbeats, 235k at most. The source has eight raises, 240k to 560k, and the table itself lists `entry` at 375k. No raise carries a reason in the source.
- **R1-8.** `Hyps.lean`'s `GrowOneSpecT` docstring names `FoldRound`, `ColumnClaim`, `GluedClaim`, `(Vec<usize>, E, E)`. The image's symbols are `(K, Vec<u16>)`, `(StackWeight, E)`, `(Vec<E>, Vec<E>)`, `(Vec<usize>, E)`, `u64`. The sizes are right.
- **R1-9.** `newT_spec` exports only the peak; `blocksT_spec` has `Canon`, the live set and the top. A caller composing after `Bytecode::new` needs the latter at `newT`. The IV preimage is not in `newT` (acknowledged).
- **R1-10.** `MemsetH`'s docstring says `a0` is kept; its post does not.
- **R1-11.** `Llff.lean`'s header still says "an exact model"; the exception is only in `HoleList.deallocate`'s docstring.
- **R1-12.** `HaltH` is defined twice (`BytecodeNew/Defs.lean`, `RingSwitch/Defs.lean`); `pilot-costs.md` gives 136 templates and 44,997 instructions, the brief 45,007 and the scope document 137.

## 3. Statements of the proved deliverables

- **D1, `AffSpecT`:** faithful and non-vacuous. `total_image` holds in every environment, since `self` is an argument. The offsets it reads are the image's.
- **D0, `EnvH`, `AllocEnv.image`, `HoldsH`/`HoldsTH`, `FrameW`:** checked against the disassembly. `ALLOCATOR` is `0xa0002008` (both `auipc` pairs in `finish_grow`, and `__rust_alloc`'s); `used` at 0, `first.size` at 8, `first.next` at 16, `bottom` at 24, `top` at 32; `Hole`'s `size` at 0 and `next` at 8. Memory is doubleword-addressed (`MachineState.mem : Word → Word`), so `FrameW` over word addresses is sound for byte stores. `DeallocateCex.envC` shows an `EnvH` with `alloc = image` exists.
- **D3:** `membersOps` matches `block_members` and `group_by_word` in `crates/verifier/src/bytecode.rs`, including the order `vec![position]` before `members`' growth, the shadowed first `order` freed after `sorted`, and `members` last. `blockMembersT_spec`, `membersOps_zero` and `blocksT_spec` have satisfiable hypotheses and the conclusions the defence states.
- **D4:** `pass_ok`, `sort_ok` and `sort_room` are exact and usable. `collect_ok` is not enough (R1-1).
- **D5:** `MainDecodeSpecT` is a coherent statement. `decodeP = 0` on a non-decodable input is sound because `InputStop` is then `a0 = 2 ∧ decodeInput = none` whatever aborted. A bytecode length not `16 * 2^k` is rejected by `is_valid_encoding_of_a_leanisa_program` before any allocation, so the zero peak there is right. `decodeAllocs` matches `main`'s five kinds of `Vec`. It is unproved, and it is a strong claim: no panic and no exhaustion on any decodable input below `2^24` words.
- **D6:** `DropSpecT` is faithful to the four nesting levels and proved from `DeallocSpecTC` alone. `HdrAt`'s second disjunct is sound: the frees write only into the vector's own blocks and into holes.

## 4. Hygiene

- `git diff fed3d90d3..e9168cb80 --stat -- Rv64mc/Core Rv64mc/Tactic Rv64mc/Proof Rv64mc/GenF lakefile.toml` is empty.
- No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide` or `implemented_by` in the diff.
- 118 axiom pins, every one within `propext`, `Classical.choice`, `Quot.sound`.
- `lake build Rv64mc Rv64mcFaithful --no-build` in the worktree: `All targets up-to-date (10728 jobs)`, so the build claim holds at the head. The only warning is Mathlib's module-system note on `Heap/Frame.lean`.
- No line over 120 characters, no em or en dash.
- `Heap/Frame.lean`'s diff also swaps `import Rv64mc.Core.HoldsB` for `LprogRiscV.Lsym`, which the defence's claim omits; harmless.

## Reproduce

```
cd scratchpad/review/p0/fuzz
python3 -I replay.py ../../h0/diff/t8.txt $PWD
python3 -I gen_cases.py $PWD 60000 7 cases.txt py.txt
(cd leanVM-t11/formal/rv64mc && timeout 900 lake env lean --run $OLDPWD/Check.lean $OLDPWD/cases.txt $OLDPWD/lean.txt)
python3 -I fuzz.py $PWD leanVM-t11/formal/rv64mc/out/genF.elf <mode> 40000 <seed>
```

Modes: `aff`, `dealloc`, `dealloc8` (allows `bottom + 8`), `rust_alloc`, `finish_grow`, `grow_one`, `do_reserve`, `memcpy`, `memset`. The logs of my runs are `run_*.log` beside the scripts.

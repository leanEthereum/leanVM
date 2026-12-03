# Review of wave B1b (rv64mc faithful image, track B), single round

- **Reviewed:** `formal/rv64mc-faithful-wb1b` at `572240e4df` (worktree `leanVM-t12`), read through `git show` and a `git archive` copy. B1's fixes `a3c2d25e0`, `75c307003`, `df2f7b666`, `6010c2a6cc`; the new work `86dc49f2d`, `6d0c877744`, `46f6ae77c0`, `d4447b6f93`, `913d80bf79`, `572240e4df`. The merges `aa82e33601` and `f32446f17e` were skipped. Nothing in the worktree was edited.
- **Verdict: clean. No critical finding, no major finding, ten nits. B1 plus B1b can merge into the faithful branch.** The one frozen-statement change is right, minimal and dischargeable by callers. All three majors of the B1 review are fixed. All six image theorems build from the committed sources with their axiom pins.

## What I checked, and how

- **Build.** I compiled all 27 modules of the wave from the `git archive` copy of `572240e4df`, against `leanVM-t12`'s oleans for everything outside the wave, with `warningAsError=true` and the slot script. Outputs went to the scratchpad only. Every module returned rc 0, so every `#guard_msgs` axiom pin passed.

  | module | time | peak |
  | --- | --- | --- |
  | `Bus/Claim` | 38 s | 6.0 GB |
  | `Bus/ClaimsFrom` | 21 s | 5.0 GB |
  | `Bus/Shifted` | 67 s | 6.2 GB |
  | `Bus/TryMap/{Cut, Nz3, Z, Nz2, Nz1}`, `Bus/TryMap` | 69 s together | 5.1 GB |
  | `Layout/TableConstraints` | 44 s | 5.5 GB |
  | `Layout/FormEval/{Parts, Loop, Mul, Entry}`, `Layout/FormEval` | 55 s together | 4.1 GB |
  | the 11 `Defs`, `Cut` and `Shared` modules | under 3 s each | 3.2 GB |

- **Heartbeats.** I compiled a scratch copy of `Bus/Shifted.lean` with `step`'s limit lowered from 1,400,000 to 1,000,000: rc 0. So `step` is under the 1M rule. The other figures in the defence were not remeasured.
- **Semantics.** I read `riscv-zkvm`'s `memOkSp1` and `alignedFor` (`RiscvZkvm/Rv64/StepOn.lean`) and `Rv64mc/Core/HoldsT.lean`'s header, for the counterexample.
- **Track L.** I read `Shared/Repr/Layout.lean`, `Shared/Contracts/Layout.lean` and `Layout/Defs.lean` on `formal/rv64mc-faithful-wl1` (`83adc4b346`, worktree `leanVM-t14`).
- **Fuzz.** I read the committed logs and the new modes' entry points. I did not rerun them.
- **Not checked:**
  - the oleans of the merged T and F modules that the wave imports (`Mem.Closure`, `Runtime.Panics`, `Field.Clmul`) were taken from the worktree as built, not rebuilt from source;
  - the disassembly was not reread: the previous review read it, and the proofs are now complete over the generated templates;
  - no kernel-checked or emulator run of the `FormEvalPre` counterexample was made (N-1).

## 1. The frozen-statement change: `FormEvalPre`'s blocks 8-aligned

**It is right, minimal, the counterexample is real, and callers can discharge it.**

- **The change.** `∀ b ∈ bs, … ∧ b.addr % 8 = 0` was added to the conjunct that already bounds each block inside the heap. Nothing else in `FormEvalPre`, `FormEvalPost`, `FormFail`, `FormEvalC` or the other five contracts changed since `f22fe211e` (`git diff` over every `Defs.lean` of `Bus/` and `Layout/`).
- **The counterexample is real.**
  - The old `Pre` holds with the terms' buffer at `0x20000004`. `BufH` only asks `b.addr = ptr.toNat`. `FormAtH` is a set of `getMem` equations at whatever addresses follow from `ptr`. The header's `RdH` aligns only the header.
  - The code then loads the first term's words through `ptr`. An 8-byte load at an address that is not a multiple of 8 gives no step (`memOkSp1` requires `alignedFor 8`), so no total run exists and `FormEvalC` was false there.
  - The defence describes the mechanism differently (N-1). The conclusion stands.
- **It is needed by the proof.** `Entry.termsAt_of` uses the new conjunct twice, as `b3` for the terms' buffer and `c3` for each monomial's buffer, to give `Rd`'s `a.toNat % 8 = 0` through `rd_heap`. Without it the reads at `ptr + 40 k + {8, 16, 24, 32}` and `mptr + 8 j` have no alignment.
- **It is minimal.**
  - The blocks of `bs` are exactly the nonempty buffers. `VecAtH` gives a capacity-0 `Vec` no block, so a dangling pointer stays unconstrained, as the "never constrain an empty buffer's pointer" rule asks.
  - Alignment of the block's address is the weakest fact that aligns every element offset, since 40 and 8 are multiples of 8.
  - The header and the column already had their own alignment in `RdH`.
- **Callers can discharge it.** The alignment comes from the same fact as the heap bounds the conjunct already asked for: `Canon.block` gives `8 ∣ b.addr ∧ l.bottom ≤ b.addr ∧ b.stop ≤ l.top` for every block in the live set, and `AllocAt` holds `Canon` through `GhostOk`. `TryMap.run` uses it this way (`hpre_24.block`). Every `Form` track L produces has its blocks in the live set:
  - `AddScaledPost`: `FormAtH … bufs` with `live'.Perm (bufs ++ live.diff own)`;
  - `SpecExtendPost`: `bs'.Perm (bufs ++ ebs)` with `bufs` in `live'`, and `ebs` in `live` and not in `own`, so in `live.diff own`;
  - `ConcatPost`, and `FreshForm` for `col` and `prod`: `live'.Perm (bufs ++ live)`;
  - a `Form` inside a `Vec<Form>` or a `Layout`: its blocks are in the owner's list (`bs = buf ++ ebs.flatten`), which is in the live set.
- **Track L needs no change for this.** L's `TermAtH` and `FormAtH` are still identical to B's pending copies, and the alignment sits in `FormEvalPre`, not in `FormAtH`. See N-2.

## 2. The B1 fixes

| B1 finding | state | evidence |
| --- | --- | --- |
| R1-1 (major): `MulBlock` false | fixed and proved | `MulBlock` takes `Rd env top` for both words. `Rd`'s third conjunct puts each word outside `[stackLimit, top)`, which excludes the earlier counterexample (the column at `sp + 0x90`). `Mul.mulBlock : MulBlock env p i` is proved for any program holding the template, with no hypothesis but `hp`, and its pin passes. Its `hE2` step discharges the reload of the high limb across the spills at `top - 184` and `top - 192` (`sp + 0x98`, `sp + 0x90`) from `hrd1.2.2`, which is exactly the obstacle R1-1 named. `mono_step` passes `rd0` and `rd1`. |
| R1-2 (major): `HX` unreachable for the empty form | fixed | `HX` asks `Saves` (the thirteen saves) instead of `Consts`. `Entry.pro` proves `HX` on the empty-form branch from the stores made before instruction 21, and `HT 0` on the other. `tail_step` reaches `HX` through `Consts.saves`. `cut_form_eval.py`'s log has `HX (empty form)=536`. |
| R1-3 (major): no random-state run for `try_map` | fixed | The `try_map` mode is in `fuzz_b1.py` (`t_try_map`). Logs `run_fuzz_b1_try_map_9501.log` and `_9511.log`: 5,000 cases each, no failure line (589 and 625 returns, 50 and 41 stops without room, 4,137 and 4,097 stops with `Fail`). Four mutation logs are committed. |
| R1-4: `Shifted.run` over 1M | fixed | split into `run`, `step`, `exitT` (section 5) |
| R1-5: pending copies | moot | both files were deleted at the merge; their users import F's and T's modules |
| R1-6 to R1-8: fuzz gaps | fixed | `check_new`, in-`Pre` `claims_from` states, mutations `frame-tight` and `prov-live` |
| R1-9: `RdH` beside `ESliceH` | open, the lead's | `ESliceH` is in the base since the merge (N-3) |
| R1-10: duplicate helpers | partly fixed | `subK` is gone and `Shared/Lemmas/Store.lean` exists; the rest is N-7 |
| R1-11: `Fail` in `status.md` | fixed | rows 79 to 81 name `TryMapFail`, `FormFail`, `ConstraintsFail` |
| R1-14: `cols.length < 2^28` | fixed | section 3 |

## 3. The new image theorems

- **Hypotheses.**

  | theorem | hypotheses besides `need` |
  | --- | --- |
  | `Bus.Claim.total_image`, `Bus.ClaimsFrom.total_image`, `Bus.Shifted.total_image`, `Bus.TryMap.total_image` | `hae` |
  | `Layout.TableConstraints.total_image` | `hae`, `hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data` |
  | `Layout.FormEval.total_image` | `hd` only |

  - `MemcpyGH`, `ClmulC`, `AbortsH` for `panic_bounds_check`, `AffSpecT`, `HaltH` and `capacity_overflow` are discharged inside each `total_image` by other image theorems.
  - `hd` is the same data word F's `Field.Clmul.total_image` takes. In `Form::evaluate` it is tied to the template's own data reference by `hL.d_c8_d07a1b83`.
  - `status.md`'s `open` column agrees.
- **Axiom pins.** `total` and `total_image` of all six carry `[propext, Classical.choice, Quot.sound]` under `#guard_msgs`, as do `mulBlock`, `pro`, `termsAt_of` and `colAt_of`. All passed in my build.
- **`cols.length < 2^28` comes from `RdH`.** `Entry.colAt_of` proves it from `cols = [] ∨ RdH env top c (16 * cols.length)` and `WindowsH`:
  - the empty case by `decide`;
  - the stack arm from `c + 16 n ≤ 0xc0000000`;
  - the heap arm from `c + 16 n ≤ env.alloc.top` with `hW.heapEnd_le`.

  `total` passes it to `term_loop` as `hcl28`. No `hae`, and no hypothesis of `total`, states it.
- **Register naming at cuts (`total_upd`).** `Shared/Lemmas/Exec.lean`'s `total_upd` is a proved lemma: it needs `R r = v` and replaces the state's register file by `updReg R r v`, which equals `R`. A wrong name is a goal that does not close, not an assumption. `TableConstraints.run` uses it 5 times, at pc 61. `mulBlock` uses it 15 times, each equation closed by `reverse_net` or `ac_rfl`.
- **The explicit `getMem_setMem_ne` steps.** Each is the library lemma, with its inequality proved by `Tactic.ne_of_toNat` from `toNat` equations stated beforehand and `omega`:
  - `TableConstraints.run`, the reload of column 13's high limb: `e216` and `e136`, the address `regs .x12 + 216` against the spill at `top - 136`, from `ReadAtH`'s range;
  - `mulBlock`'s `hE2`: `t1` and `t2`, against `Rd`.

  Nothing is assumed about addresses beyond the contract's `Pre`.
- **Loop measure.** `Shifted`'s `Total.loop` runs on `k` from `fs.length - 1`, with `ih` at `k' < k`. `Form::evaluate`'s two loops are in `Parts.mono_loop` and `Loop.term_loop`; I did not reread those two inductions, the build covers them.

## 4. The latest `WFcommon` rules against B's six contracts

All six contracts are now proved at the image from environment facts only. So none of them can admit a `Pre` state at which the code faults, overwrites what it reads, or reads an unstated word: rules 1 to 3 below are settled by the kernel. I still read the statements for each.

| rule | `ClaimC` | `ClaimsFromC` | `ShiftedC` | `TryMapC` | `ConstraintsC` | `FormEvalC` |
| --- | --- | --- | --- | --- | --- | --- |
| alignment of doubleword reads | slot `% 8`; point by `SliceAt` (`% 8` inside the nonempty arm) | slot and array `% 8` | slot and iterator `% 8`; slice and `&beta` by `ReadAtH` | result and captures `% 8`; `memory_low` by `SliceAt`; `&memory` `% 8`; `memory`'s buffer a block in use | slot `% 8`; opcode word and columns by `ReadAtH` | header and column by `RdH`; the blocks by the new conjunct |
| `OffFree`, allocator's static excluded | written slot on the caller's stack at or above `sp`; point in a block in use | slot and array on the stack; claims' blocks in use | slot and iterator on the stack; slice and `beta` on the stack or in a block in use | result, captures and `&memory` on the stack; buffers in blocks in use | slot on the stack; reads by `ReadAtH` | allocates nothing |
| bottom-tested loops | no loop | no loop | loop entered only with `fs ≠ []` (`hx0`, `Inv`'s `k < fs.length`) | no loop | no loop | term loop entered from `pro` only on `len ≠ 0`; monomial loop's head asks `j < length` |
| chainable posts | holds | holds | holds | holds | holds | holds |

- **`OffFree`.** No B contract has an "outside the heap" arm other than "on the caller's stack, at or above `sp`", and the stack is above the allocator's static (`w2 : env.alloc.heap + env.alloc.statSize ≤ env.stackLimit.toNat`, from `WindowsH`). `FormEvalC`'s `RdH` has a bare "inside the heap" arm, which is sound for a function that reaches no allocator.
- **Chainable posts.** No B1 function updates a caller's structure in place. Each post names the result and the new blocks (`live' = bs ++ live`, fresh). The write set is `HeapW env live [] Out`, or `StackW` with `Out = False` for `Form::evaluate`. So every input (`memory`'s `Vec`, the point, the column, the `Form`) is unchanged, and the caller keeps its representation by the `keep` lemmas (`EVecAtH.keep`, `readAtH_keep`). I found no input a caller would pass again whose address or representation the posts leave unstated.

## 5. Heartbeats and hygiene

- **`Shifted.step`: 921,086 measured, limit 1,400,000.** It has a reason beside it ("the loop body: one executor run to the back edge or the exit"), the limit is 1.5 times the measurement, and it compiles at 1,000,000. It is one loop body, so it cannot be cut at a loop head again. See N-4 for the margin.
- **Other raises.** Each has a reason beside it and its measurement in the defence's table: `Shifted.run` 290,000; `TryMap.run`, `nz1`, `nz2`, `nz3`, `z`; `TableConstraints.run` 870,000 and `tail` 250,000; `mulBlock` 640,000 with `maxRecDepth 16384`. `Claim.run` (1,100,000) and `ClaimsFrom.run` (520,000) are B1's, unchanged.
- **Trust.** No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by` or `unsafe` in `Bus/`, `Layout/`, `Shared/Lemmas/Store.lean` or `Shared/Lemmas/Move.lean`.
- **Statements unchanged by the split.** `Shifted.total_image` is textually identical to B1's. `Claim.total_image` and `ClaimsFrom.total_image` lost only the `MemcpyGH` hypothesis at the merge.

## Findings

All are nits.

### N-1 (nit): the counterexample's mechanism is misdescribed, and it was not run

- **Where:** `wb1-defence.md` section 6, "Frozen statement changed"; the message of `6010c2a6cc`.
- **Issue.** Both say an 8-byte load at a misaligned address "reads the aligned doublewords around its address" and that "the post fails". In this machine such a load gives no result at all (`memOkSp1`, `alignedFor 8`), so the run is not total. The first faulting load is the term's header word at `ptr + 8`, not the coefficient at `ptr + 24`.
- **Also.** `WFcommon` section 7 asks that a contract found false be shown by a `capture.py` run or a kernel-checked run. Neither is committed for this one. The argument from the semantics is enough to accept the change.
- **Fix.** Correct the sentence in the defence.

### N-2 (nit): "Track L must carry it over" is not needed as written

- **Where:** `wb1-defence.md` section 6; `wb1b-defence.md` section 4 ("L's `FormAtH` to carry the alignment").
- **Issue.** The alignment is a conjunct of `FormEvalPre`, and L's `FormAtH` is identical to B's pending copy, so L has nothing to change. Moving the alignment into `FormAtH` would be a different, larger change to a representation L's proved contracts use.
- **Fix.** At the merge, re-point `FormEval/Defs.lean` at L's `TermAtH` and `FormAtH` (a namespace change) and drop the note. Or, if the lead does want alignment inside `FormAtH`, say so as a decision.

### N-3 (nit): `RdH` beside F's `ESliceH` (B1's R1-9, still open)

`ESliceH` is in the base since `aa82e33601` (`Shared/Contracts/Multilinear.lean`), so the amendment's "F's predicate is not in this base" is stale. The two differ: `ESliceH` allows any window address below `stackLimit` or at or above `sp`, where `RdH` allows the stack from `sp` or the heap. Unifying them would change `FormEvalPre`, so it would need its own statement review. Leaving `RdH` is acceptable.

### N-4 (nit): `Shifted.step` sits 8% under the 1M rule

A change to the executor's closers or to the toolchain can push it over. Its statement is a pasted goal: about 50 hypotheses with generated names (`hpre_13`, `w1` to `w8`, `e48` to `e80`), one binder a line. Bundling the entry facts into one structure or predicate would shorten the statement and probably the per-goal cost. Not needed for the merge.

### N-5 (nit): the amendment in `wb1-defence.md` describes the state before the merge

- R1-5 says both pending modules "stay"; they were deleted at `aa82e33601`.
- R1-10 puts `le_alignSize` in `Shared/Lemmas/Copy.lean`; it is `Repr/Vec.lean`'s, and B's file is now `Move.lean`.

`wb1b-defence.md` has the current state, so nothing is hidden. One sentence in the amendment pointing to it would do.

### N-6 (nit): `wb1b-defence.md` has no build evidence

`REVIEW.md` asks for the exact command and result of each build and pin. The defence gives heartbeats and fuzz seeds only. The builds reproduce (table above).

### N-7 (nit): duplicate helpers (B1's R1-10, partly open)

- `shl4_ofNat` is defined twice with different statements (`Bus/TryMap/Cut.lean`, `Layout/FormEval/Parts.lean`), beside `Shared/Lemmas/Store.lean`'s `shl4` and F's `Multilinear/IndexMle.lean`'s `shl4`.
- `mem0`, `mem0_frame` and `affR` are written once per proof file, now also in `TableConstraints.lean` and as `mem1` in `TryMap/Cut.lean`. The defence proposes a generic `saves`/`affArgs` for the lead.
- `TableConstraints.lean`'s `fin3` and `blk4` families repeat `ClaimsFrom.lean`'s `fin` and `Store.lean`'s `vecHdr` pattern.

### N-8 (nit): leftovers in statements and options

- A lone ` :` line is left where `hM` was removed, in `Bus/Claim.lean`, `Bus/ClaimsFrom.lean` and `Bus/TryMap.lean`'s `total_image`.
- `MulBlock` keeps `inWindow … 16` and `… % 8 = 0` beside the two `Rd`s, which imply the alignment and both 8-byte windows.
- `Mul.lean`'s `set_option linter.unusedSimpArgs false in` has no reason beside it.

### N-9 (nit): lines over 120 characters

`Bus/Claim.lean` lines 116 and 232, `Layout/TableConstraints.lean` line 752, `Shared/Lemmas/Move.lean` line 4, `fuzz_b1.py` line 413.

### N-10 (nit): the `try_map` fuzz mix

About 82% of each seed's cases stop with `Fail` and about 12% return (589 and 625 returns in 5,000). The rule's 2,000 cases are met, and the theorem is now proved, so this only matters if the mode is reused for a later contract: bias the columns towards in-range.

## Answers to the brief

1. **The frozen-statement change** is right and minimal. The counterexample is real: the run faults at the first misaligned load. Callers discharge it from `Canon.block` for every `Form` that L's `add_scaled`, `spec_extend`, `concat`, `col` and `prod` return or keep.
2. **The B1 fixes.** `MulBlock` takes `Rd` for both words, the earlier counterexample is excluded, and `mulBlock` is proved with its pin. `HX` over `Saves` is reached and proved for the empty form in `pro`. The `try_map` mode and its logs are committed.
3. **The image theorems.** Hypotheses are `hae` and `hd` only (`FormEval`: `hd` only). Pins pass. `cols.length < 2^28` is derived from `RdH` in `colAt_of`. `total_upd` and the `getMem_setMem_ne` steps are sound by construction.
4. **The four latest rules** hold of all six contracts.
5. **Heartbeats.** `Shifted.step` is under 1M (confirmed at a 1,000,000 limit) and has a reason. Hygiene items are nits N-4 to N-9.

## Verdict

**Clean: B1 plus B1b can merge into the faithful branch.** Under `WFcommon` section 13 the proofs need no second round. The one changed frozen statement has had its full check here and needs no further change. At the merge the lead should re-point `FormEval/Defs.lean` at L's `FormAtH` (N-2), decide on `RdH` versus `ESliceH` (N-3), and correct the counterexample's wording in the defence (N-1).

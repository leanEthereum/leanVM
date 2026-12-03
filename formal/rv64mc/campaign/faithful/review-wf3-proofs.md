# Review of wave F3's proofs: `powers`, `stack_offsets`, `eq_above` (one round)

Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-faithful-wf3` (confirmed with git), head `225e8c54b2`. Read-only: nothing edited or committed. The proof files in the working tree are the committed ones (`git status` shows only two untracked files of other work, under `Rv64mc/Proof/`), and none of them changed after their commits (`git diff d837343e46 HEAD` on the three proofs' files is empty).

Scope: `9c35ba1f04` (`powers`), `a07bd394df` (`stack_offsets`), `d837343e46` (`eq_above`); 26 files, 3329 lines. Paths below are relative to `formal/rv64mc/Rv64mcFaithful/ProofF/`.

## Verdict

| proof | verdict |
| --- | --- |
| `Field.Powers.total_image` | accept (minors 2, 8 optional) |
| `Multilinear.StackOffsets.total_image` | accept after fixes (M1) |
| `Multilinear.EqAbove.total_image` | accept after fixes (minors 1, 3, 4: dead lemmas, a wrong header, a duplicate of a Shared lemma) |

No critical finding. Nothing found touches soundness: the statements are the frozen ones, the axioms are the three standard ones, the callees are the image's functions, and the budgets match the code. Every finding is about quality.

## (a) Statement integrity: clean

- **Types.** `#check` on a scratch file (`lake env lean`, rc 0) gives exactly the three statements of the brief: `env`, `hae : env.alloc = AllocEnv.image`, for `powers` and `eq_above` `hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data`, `hn : 384 / 80 / 368 ≤ need`, conclusion `PowersC / StackOffsetsC / EqAboveC env (liftProg GenF.fns) GenF.Idx.… need`. No other hypothesis.
- **Frozen contracts unchanged.** `powersP`, `PowersPre`, `PowersPost`, `PowersC` (`Shared/Contracts/Field.lean:127-149`): textually identical to the freeze `0cd273a88b` (the only diff in that stretch of the file is an unrelated `ESumChainC.toContractTH` added after it). `stackOffsetsP` to `EqAboveC` (`Shared/Contracts/Multilinear.lean:136-199`): identical to `3c23e7f477`, the approved `StackOffsetsPre` fix; against `0cd273a88b` the only changes to these three are that fix and docstrings. Beneath them: `Shared/Repr/Vec.lean` changed only by qualifying `Layouts.Vec.*` as `GenF.Layouts.Vec.*` (same terms); `Shared/Repr/Multilinear.lean` changed only `RingWeight*`, which none of the three contracts uses; `Shared/Contracts/Mem.lean` only gained `OffFree`; `CoreH/Contract.lean`, `CoreH/HoldsT.lean`, `Heap/Frame.lean` did not change.
- **Hypotheses.** `hae` and the mask are taken the way the other tracks take them: 17 `*Image.lean` files take `hae : env.alloc = AllocEnv.image` (for example `Drop/DropGlueClaimImage.lean:25`, `Whir/DeriveConfigImage.lean:26`), and the mask pair appears in the same form at 19 sites, starting with `Field/Clmul.lean:69` and `Multilinear/EqEval.lean:204`. Both are facts about `env` only, so they are discharged once where `env` is built, like the others (`Main/DecodeStmt.lean:153` already assumes `env.alloc = AllocEnv.image`). `hae` is needed, not decorative: the allocator's static address (`eA`), `imgFacts`, and `not_room` (the size check's stop is a stop without `Room` only because the image's heap ends at most at `0x78000000`).
- **Axioms.** Run independently on a scratch file: all six (`total` and `total_image` of each) depend on `[propext, Classical.choice, Quot.sound]` only. Each of the six also has a `#guard_msgs`-pinned `#print axioms` in its module.
- **Cone.** In the 26 files: no `sorry`, `native_decide`, `axiom`, `implemented_by`, `unsafe`, `opaque`, `extern`, `bv_decide`. The axiom list rules out `sorryAx` and `Lean.ofReduceBool` in the whole cone, the callees' proofs included.

## (b) Callee contracts: the image's real functions, at the right `Idx`

`total` takes each callee at the template's link index (`L.<callee>.idx`); `total_image` instantiates `L` with `GenF.….link` through `tmpl_eq` and `wf`, so the indices are the generated ones, each tied to the image by a `kernel_eq wf_<callee>` (function at that index has the call site's entry address).

| function | callee (link field) | `Idx` in `link` | instantiated with | match |
| --- | --- | --- | --- | --- |
| `powers` | `allocateFirstFit` | `LinkedListAllocator.Hole.HoleList.AllocateFirstFit` | `Alloc.AllocateFirstFit.total_image env` | yes |
| | `capacityOverflow` | `Alloc.RawVec.CapacityOverflow` | `Alloc.Halt.capacity_overflow_image env _` | yes |
| | `clmul` | `Verifier.Field.Clmul` | `Clmul.total_image env hd` (160 ≤ need - 160) | yes |
| | `halt` | `VerifierRv64.Halt` | `Alloc.Halt.halt_image env` | yes |
| | `growOne` (`RawVecE.GrowOne`) | not a hypothesis | proved unreachable (`Powers/Loop.lean:149`) | fine |
| `stack_offsets` | `allocateFirstFit` | as above | as above | yes |
| | `memset` | `Idx.Memset` | `Mem.Memset.memsetH_image env (by rw [hae]; rfl) _` | yes |
| | `halt` | `VerifierRv64.Halt` | `halt_image` | yes |
| | `panicBoundsCheck` | not a hypothesis | proved unreachable (`StackOffsets/Inner.lean:68`) | fine |
| `eq_above` | `allocateFirstFit` | as above | as above | yes |
| | `eqEval` | `Verifier.Multilinear.EqEval` | `Multilinear.EqEval.total_image env hd` (272 ≤ need - 96) | yes |
| | `deallocate` | `LinkedListAllocator.Hole.HoleList.Deallocate` | `Alloc.Deallocate.total_image env` (80 ≤ need - 96) | yes |
| | `capacityOverflow` | `Alloc.RawVec.CapacityOverflow` | `capacity_overflow_image env _` | yes |
| | `sliceIndexFail` | `Core.Slice.Index.SliceIndexFail` | `Runtime.Panics.sliceIndexFail_image env _` | yes |
| | `halt` | `VerifierRv64.Halt` | `halt_image` | yes |

The allocator's static: `hA` is `wf.d_ALLOCATOR.trans rfl`, that is `link.d_ALLOCATOR.addr = 0xa0002008`, which is `AllocEnv.image.heap`.

## (c) Budgets: match the code and `GenF.Needs`

| function | frame in the template | callees' need (`GenF.Needs`) | `total` | `total_image` | `GenF.Needs` |
| --- | --- | --- | --- | --- | --- |
| `powers` | `sp += 0x…ff60` = 160 | `clmul` 160, `grow_one` 224, others 0 | `160 + needC` | 384 ≤ need | 384 |
| `stack_offsets` | `sp += 0x…ffb0` = 80 | `memset` 0, others 0 | `80 + needM` | 80 ≤ need | 80 |
| `eq_above` | `sp += 0x…ffa0` = 96 | `eq_eval` 272, `deallocate` 80, others 0 | `96 + needE` | 368 ≤ need | 368 |

Each `Fx.room` is `stackLimit + frame + need_callee ≤ top`, and `total_image` passes `need - frame` to the callees with the `omega` side goals `160 ≤ need - 160`, `272 ≤ need - 96`, `80 ≤ need - 96`. For `powers` the proof itself needs only 320 (`grow_one`, the 224, is unreachable); 384 is `GenF.Needs`' figure, which is what callers budget, so the theorem is stated where it will be used. No change asked.

## (d) Quality

### Major

**M1. `StackOffsets/Cut.lean:113-134` copies four declarations verbatim from `Field/Powers/Cut.lean:180-201`.** `Bk`, `Hp`, `blk_not_prot`, `blk_not_hole` are byte for byte the same (`diff` of the two ranges is empty), in the same track and wave. WFcommon section 7: "Shared modules, never a copied helper". `EqAbove/Cut.lean:46` already shows the other way: `open Rv64mc.ProofF.Field.Powers (BufAt Bk Hp blk_not_prot blk_not_hole)`. The defence's list of "helpers for `Shared/` later" for `stack_offsets` does not name these four, so the lead would not find the copy from it. Fix: move the four (and `BufAt` with `push`, `frame`) to a `Shared/Lemmas` module (for example beside `allocAt_block` in `Shared/Lemmas/Block.lean`, or a new `Shared/Lemmas/NewBlock.lean`), in its own commit as WFcommon asks, and have `Powers`, `StackOffsets` and `EqAbove` open it; at the least, delete the copy in `StackOffsets/Cut.lean` and open `Field.Powers`' as `EqAbove` does. `ScalerNew/Cut.lean:212` has a third, specialized `Bk` (fixed size 22528) with its own `blk_not_prot` and `blk_not_hole`; folding it in is optional.

### Minor

1. **Dead lemmas in `EqAbove/Cut.lean`**: `pro_getMem` (line 75) and `and63` (line 175) are used nowhere (no reference in `Rv64mcFaithful/` outside their own declarations; the other `and63`s in the tree are Keccak's own). The header's "Main results" lists both. Fix: delete them and their header entries.
2. **`Field/Powers/Cut.lean:101` `shl4` duplicates `Shared.shl4`** (`Shared/Lemmas/Store.lean:29`, the same statement with the weaker bound `< 2^60`). `Store.lean` reached this branch with the merge of `72ae904025`, after `powers` was committed, so it was not a copy when written; it is one now, and `EqAbove` (written after the merge) calls it as `Field.Powers.shl4` at `Entry.lean:88,93`, `EntryT.lean:67`, `TailB.lean:119`. Fix: drop it and use `Shared.shl4` (hypothesis `by omega` from `< 2^59`).
3. **`EqAbove/Cut.lean:222` `eslice_drop` restates `Shared.Contracts.ESliceH.sub`** (`Shared/Lemmas/Transcript.lean:387`), which was on the branch when `eq_above` was written; `Keccak/Open/PSumC.lean:39` has a third copy under the same name. The local one differs by the pointer's form (`ptr + ofNat v <<< 4` instead of `ptr + ofNat (16 * v)`) and by lowering `sp`. Fix: derive it from `ESliceH.sub` (one rewrite of the pointer, then the `sp` weakening that `eslice_frame` already does), or name it in the defence for the lead's deduplication; the defence lists it as a new helper without saying a Shared one exists.
4. **`EqAbove/TailB.lean:12`**: the header's "Main results" says `tailB`; the theorems are `tailB1` and `tailB2`.
5. **`EqAbove/Cut.lean:182` `not_room` is `Powers/Cut.lean:108`'s with `eqAboveP` for `powersP`**, two definitions with the same body (`if d = 0 then 0 else alignSize (E.byteSize * d)`); `eqAboveP_pos` and `powersP_pos` likewise. A single lemma over `alignSize (16 * d)` in Shared would serve both and `eq_kernel` next (the contracts' module doc names it as the next user). Optional.
6. **`EqAbove/Cut.lean:34` imports `Multilinear.StackOffsets.Cut` and seems to use nothing from it** (no `StackOffsets` name occurs in `EqAbove/`; the namespaces are siblings, so nothing is reached unqualified). It puts `stack_offsets`' template and the legacy `Proof.Multilinear.StackOffsetsW.Vals` in `eq_above`'s cone. Not verified by a build (read-only review). Fix: drop the import and rebuild `EqAbove/Cut`.
7. **Repetition in `EqAbove/TailB.lean:135-152`**: three identical five-line branches ("`d = 0` here: never"). Fix: one `iterate 3` block, or a `have` before `rv_symTH` that the three branches `exact`.
8. **Fragile goal handling**, in the house style but worth a line each:
   - `StackOffsets/Max.lean:53-86`: `all_goals first | … | …`, then `all_goals try (…)` whose failure silently leaves the goal for the next `all_goals`. A change in the executor's goal set will fail far from its cause. The two wraps at lines 66-68 (`e10, rfl,` / `h11, ?_, hZ⟩`) and `Inner.lean:64-66` look like leftovers of an edit.
   - `StackOffsets/Inner.lean:79-84`: `St.keep` is given the executor's register file as an explicit 32-argument `Tactic.rf` term. `refine … (St.keep (R' := _) …)` after the goal fixes `R'`, as `Powers/Loop.lean:101` and `EqAbove/Loop.lean:80` do with `fun R' => St.keep (R' := R') …`, avoids restating it.
   - Positional projections into the state predicates: `StackOffsets/Cut.lean:161` (`hS.2.2.2.2.2.2.2.2.1`), `hwf.2.2.2.2.2.2.1` in `Powers/Entry.lean:87` and `EqAbove/Entry.lean:96`. `obtain` with names, as the neighbouring lemmas do, survives a reordering.
9. **`EqAbove/Loop.lean:120-121`**: no blank line between the end of `step51` and `loop51`'s docstring.
10. **`campaign/faithful/status.md:59`**: the `powers` row gives its environment facts as the clmul mask only; the theorem also takes `hae` (rows 56 and 58 say so for the other two).

### Checked and clean

- **Heartbeats.** One raise in scope: `Field/Powers/EntryT.lean:41`, `set_option maxHeartbeats 500000 in`, with its reason on the line above, per declaration, and about 1.5 times the defence's measured 329,875, as WFcommon section 6 asks. The brief for this review says "none claimed"; the defence's section 2 does claim this one for `powers` and none for the other two, and the code agrees with the defence. No other `maxHeartbeats`, `maxRecDepth` or `synthInstance` option in the 26 files; the only other `set_option` is `rv_sym.heap true`.
- **Line length.** No line over 120 characters (counted in characters) in the 26 files.
- **Dashes, whitespace.** No em or en dash, no trailing whitespace.
- **Measurements in comments.** None. The comment at `Powers/EntryT.lean:40` gives instruction and call counts, which are facts of the code, not measurements.
- **Comments.** Module headers, one docstring per declaration, short branch comments; nothing superfluous.
- **Legacy import.** `StackOffsets/Cut.lean:31` imports `Rv64mc.Proof.Multilinear.StackOffsetsW.Vals` (`stF`, `stIn`, `init`, `big`, `wordsAt_*`, `max_take`, `stF_top`, `take_all`) rather than copying it, as WFcommon asks, and the defence says so.
- **No other dead declaration** in the three scopes or in `Shared/Lemmas/StackWords.lean` (`gsn` has 26 uses in the tree, `getMem_setMem_below` and `VecAtH.move` are used by `powers`).

## (e) Build: up to date, by Lake's traces and by the `.olean` times

- `lake build --no-build Rv64mcFaithful.ProofF.Field.PowersImage Rv64mcFaithful.ProofF.Multilinear.StackOffsetsImage Rv64mcFaithful.ProofF.Multilinear.EqAboveImage`: `All targets up-to-date (5348 jobs)`, rc 0. This is the stronger of the two checks: Lake compares each module's trace (source hash and imports), so every module in the three cones is built from the current sources, the `#guard_msgs` axiom pins included.
- `.olean` times against sources: all 26 modules have an `.olean` newer than their source (`Powers/*` sources 07:43, oleans 10:08; `StackOffsets/*` sources 10:05-10:06, oleans 10:08; `EqAbove/*` sources 10:40-10:49, oleans 10:43-10:50; all 2026-12-03 UTC).
- Independent of both: the scratch file importing the three `*Image` modules elaborated with rc 0 (`scratchpad/review/AxWf3.lean`, output in `AxWf3.out` beside it).

No build log was consulted; none was needed.

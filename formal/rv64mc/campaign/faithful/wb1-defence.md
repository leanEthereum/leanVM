# Defence: wave B1 (track B's first wave, `waves.md` 3.4)

- **Worktree / branch:** `leanVM-t12`, `formal/rv64mc-faithful-wb1`.
- **Base:** `aadb65608` (the waves' base); merged on the way `ade1f7dcf` (batch I's `capture.py` fixes) and `48a135af9` (WFcommon's `DstOk` rule), both docs and Python only.
- **Head:** the commit that adds this file.
- **Brief:** wave B1: `Form::evaluate`, `Table::constraints`, `verify_bus_balance` closures 0, 1 (`[usize; 2]::try_map`) and 5 (`from_iter`), `Vec<ColumnClaim>::from([_; 2])`, and the map of `verify_bus_balance`; `WFcommon.md` exactly, including the rules from the review of batch I; every contract fuzzed first.
- **Commits, oldest first:** `9e4439438` shared bus representations and copy lemmas; `5732a8e72` the six contracts, the pending copies of tracks F's and L's statements, the capture fuzz, the map of `verify_bus_balance`; `726399188` closure 0 and `Vec<ColumnClaim>::from` at the image; merge of `48a135af9`; `9c98858db` the random-state fuzzer and its logs; `40551d708` `from_iter` with closure 5 at the image; `6d1db1e36` `Form::evaluate`'s map, cut predicates and loop parts (partial); the head, this file and the `status.md` hashes.
- **Workers.** The lead of this wave wrote the contracts, both fuzzers, the shared modules, closure 0 and `from`; five forks wrote the map of `verify_bus_balance`, `from_iter` (finished), and drafts of `try_map`, `Table::constraints` and `Form::evaluate` (partial). The two unfinished drafts are not committed: `scratchpad/run-wb1/wip/TryMap.lean`, `scratchpad/run-wb1/wip/TableConstraints.lean`.

## 1. Results

| function | contract | state | theorem | open hypotheses |
| --- | --- | --- | --- | --- |
| `verify_bus_balance` closure 0 | `ClaimC` | image | `Bus.Claim.total_image` | `hae`, `MemcpyGH` |
| `Vec<ColumnClaim>::from([_; 2])` | `ClaimsFromC` | image | `Bus.ClaimsFrom.total_image` | `hae`, `MemcpyGH` |
| `from_iter` (closure 5) | `ShiftedC` | closed | `Bus.Shifted.total_image` | `hae` |
| `[usize; 2]::try_map` (closure 1) | `TryMapC` | fuzzed | none | |
| `Table::constraints` | `ConstraintsC` | fuzzed | none | |
| `Form::evaluate` | `FormEvalC` | parts 3/7 | `Layout.FormEval.{epi, mono_step, mono_loop, tail_step}` over `MulBlock` | `MulBlock` (stated), the panic stub |

The map `maps/verify_bus_balance.md` (42 parts of at most 150 instructions and 8 calls, every one of the 154 call sites with its contract) and `maps/form_evaluate.md`.

The image theorems, exactly:

```lean
theorem Bus.Claim.total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Verifier.Bus.VerifyBusBalance.Closure0 ≤ need)
    (hM : MemcpyGH env (liftProg GenF.fns) GenF.Idx.Memcpy GenF.Needs.Memcpy) :
    ClaimC env (liftProg GenF.fns) GenF.Idx.Verifier.Bus.VerifyBusBalance.Closure0 need
theorem Bus.ClaimsFrom.total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Alloc.Vec.VecColumnClaim.AsFromArrColumnClaimN2.From ≤ need)
    (hM : MemcpyGH env (liftProg GenF.fns) GenF.Idx.Memcpy GenF.Needs.Memcpy) :
    ClaimsFromC env (liftProg GenF.fns) GenF.Idx.Alloc.Vec.VecColumnClaim.AsFromArrColumnClaimN2.From need
theorem Bus.Shifted.total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapHe708b3b5.FromIter ≤ need) :
    ShiftedC env (liftProg GenF.fns) GenF.Idx.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapHe708b3b5.FromIter need
```

The contracts are the `def`s of `Bus/Claim/Defs.lean`, `Bus/ClaimsFrom/Defs.lean`, `Bus/TryMap/Defs.lean`, `Bus/Shifted/Defs.lean`, `Layout/TableConstraints/Defs.lean`, `Layout/FormEval/Defs.lean`; each is `∀` Model arguments, a `ContractTH`/`ContractXTH`/`HoldsTH` whose post is the Model's value in memory or registers.

## 2. Decisions

### 2.1 The contracts' shapes

- **What.** Five `alloc` functions as `ContractTH` (`ClaimC`, `ClaimsFromC`, `ShiftedC`) or `ContractXTH` (`TryMapC`, `ConstraintsC`), each quantified over its Model arguments (the point, the claims, the fingerprints and `beta`, the table and its columns); `Form::evaluate` (no allocator) a plain `HoldsTH` with `W := fun regs m a => StackW env (regs .x2) (fun _ => False) a` and the stop `r' .x10 = 2 ∧ FormFail f cols` (R1-4's form).
- **Why.** `TryMapC`, `ConstraintsC` and `FormEvalC` index announced data with a bounds check whose panic the Model's `getD` does not have; R1-2 requires `Fail` to be the Model's failure on the arguments: `TryMapFail` (a column at or past `memory`'s length), `ConstraintsFail` (`JUMP` with at most 13 columns), `FormFail` (a monomial's index at or past the column). Each `Post` states `¬ Fail` (R1-1: the post implies `¬ Fail`), so the stop is exact both ways. The three others cannot panic on inputs meeting `Pre`: `ContractTH` with `HeapStop`. Rejected: a `Pre` excluding the panics (`memory.length = 2`, `cols.length = 14`, every index in range), which the callers could establish but which would make the contracts narrower than the Model's mirrors for no gain.
- **Claims.** Every `Fail` is false at every dynamic call on the fixtures (the capture runs below); every `Fail` makes the code stop (`fuzz_b1.py`'s `constraints` and `form_eval` modes: 669 and 910 stops, each with `Fail`).
- **Evidence.** `contract-fuzz/run_capture_b1_9302.log` (last line: `72 runs, 3916 calls checked, 0 failures (Pre 0, other 0) ... ClaimC 44, ClaimsFromC 22, ConstraintsC 132, FormEvalC 3630, ShiftedC 66, TryMapC 22`), with the fixed `capture.py` (stop hooks `stop_exact`/`stop_fail` per contract, frames, windows); `contract-fuzz/run_fuzz_b1_*_9401.log` (3000 random states each, 0 failures).

### 2.2 Where each `Pre` conjunct comes from (call sites, `sites2.py` and `maps/verify_bus_balance.md`)

- `ClaimC`: the slot `sp + 0x3c0` of `verify_bus_balance` (caller's stack, 8-aligned); the point is `point[..log_memory]` or `point[..log_bytecode]` (a prefix of the GKR point's `Vec<E>`, a block in use; the caller checks the prefix length against `point.len` first), or empty with the dangling pointer when the depth is 0 (`SliceAt`'s `n = 0` arm); the value's limbs are the scalars read from the stream.
- `ClaimsFromC`: the header slot and the `[ColumnClaim; 2]` array both on `verify_bus_balance`'s stack, apart; the claims are `try_map`'s output, whose point buffers `TryMapC`'s post puts in the live set (`b0`, `b1`).
- `TryMapC`: the output array on the caller's stack; the captures (`memory_low`'s pointer and length, `&memory`) on the caller's stack, `memory` a `Vec<E>` whose buffer is `next_scalars(2)`'s, in use.
- `ShiftedC`: the iterator `(start, end, &beta)` on the caller's stack; the fingerprints `vec![...]` (a block in use) or the count side's `vec![]` (empty, pointer 8: `fs = []` arm); `beta` on the caller's stack.
- `ConstraintsC`: `self` is `tables[i]` (a block in use: `ReadAtH`); the columns are `next_scalars(width)`'s buffer in `table_sumcheck`.
- `FormEvalC`: the `Form`'s header on the caller's stack (`verify_bus_balance`) or in a `Vec<Form>`'s buffer (`table_sumcheck`); the column is a table's padding or its evaluations.
- **The `DstOk` rule (`48a135af9`).** Every region these functions store through is a `Pre`-stated slot on the caller's stack (`sp ≤ a0`, `a0 + size ≤ 0xc0000000`, 8-aligned: `DstOk`'s stack case) or a block the function allocates; the points, arrays, captures, iterators, tables, forms and columns are only read. No contract changed.

### 2.3 Which caller uses each `Post` conjunct

`verify_bus_balance` (B4) builds `claims` from `TryMapC`'s two claims and their blocks (`ClaimsFromC`'s `Pre`), pushes two `ClaimC` claims (their blocks join the `Vec`'s), uses `ShiftedC`'s `Vec<E>` as `dot`'s argument and frees it (its `bs`), evaluates `FormEvalC` on each block's form against the table's padding; `table_sumcheck` (B3) uses `ConstraintsC`'s `Vec<E>` as `dot`'s second argument and frees it, and `FormEvalC` in its terminal sum. The live set `bs ++ live` with `b ∉ live` is what `HeapPost.trans` and the later `deallocate` sites need.

### 2.4 Proof structure (closure 0 and `from`)

- **What.** `run`: one executor run (`rv_autoTH ... stop []`) over a fixed ghost allocator `g` (`Pre ∧ AllocAt g live ∧ g.list.hi ≤ τ`), then `total` by `HoldsTH.of_forall` (own forced `[]` by the `Pre`), then `total_image` from the generated link. The allocation goes through `alloc_site`/`alloc_site_err`/`galloc_none_not_room` (`Heap/Step.lean`), the copy through `getMem_copy` (new, `Shared/Lemmas/Copy.lean`), the final stores through local `fin`/`fin_keep`/`claimAt_fin` (closure 0) and `claimsAt_fin` (`from`).
- **Why not cut.** 61 and 41 instructions, 3 calls each: one run is far below WFcommon's part size.
- **Claims.** No `sorry`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`; the axiom pins of `total` and `total_image` are `[propext, Classical.choice, Quot.sound]`.

- **`from_iter` (`Shifted.lean`).** One `rv_autoTH ... stop [80]` to the loop head (the empty slice stores `(0, 8, 0)` without allocating; the allocation's failure gives `¬ Room`; `capacity_overflow` is unreachable, `16 n < 2^32`), then `Total.loop` with the invariant `Inv` at label 40: the registers, the allocator with the new block in use, every word outside the entry's write set kept, the saves, `Static`, `WindowsH`, the code, and the elements written so far as `limbs (beta + f)`.

### 2.5 Shared helpers (each in its own commit, for the lead to deduplicate)

- `Shared/Repr/Bus.lean` (track B's module of `waves.md` 2.2): `ReadAtH`, `ColumnClaimAtH`, `ColumnClaimsAtH`.
- `Shared/Lemmas/Copy.lean`: `le_alignSize`, `getMem_copy`, `PVecAtH.move`, `EAtH.keep`, `EVecAtH.move`. `Shared/Lemmas/ColumnClaim.lean`: `ColumnClaimAtH.move`.

### 2.6 Frozen statements not in this base (stated here, flagged for reconciliation)

- `Layout/Pending.lean`: track F's `ClmulC`, verbatim from `formal/rv64mc-faithful-wf1` (`ed4b1d0c9`), in namespace `Layout.Pending`.
- `Layout/FieldPending.lean`: track F's `Shared/Lemmas/FieldBlocks.lean` and `Exec.lean` (`88747d58a`), verbatim, the tactic renamed `field_norm_b1`.
- `Layout/FormEval/Defs.lean`'s `TermAtH`, `FormAtH`: track L's `FormAtH` (`waves.md` 2.2), not yet frozen by L; mine is `VecAtH 40 TermAtH` at `GenF.Layouts.Form.terms`, a term a `UsizeVecAtH` at `VecUsizeE.f0` and the coefficient at `f1`.
- Track T's panic stub `panic_bounds_check` as `AbortsH env p GenF.Idx.Core.Panicking.PanicBoundsCheck GenF.Needs...` (the shape `Alloc.Halt.panic_fmt_image` has), and `MemcpyGH` (exists, `BytecodeNew/Cut.lean`).

### 2.7 Heartbeat raises

Measured with `set_option Elab.async false in #count_heartbeats in` on a scratch copy:

| declaration | used | limit set |
| --- | --- | --- |
| `Bus.Claim.run` | 742,334 | 1,100,000 |
| `Bus.ClaimsFrom.run` | 347,380 | 520,000 |
| `Bus.Shifted.run` | 2,055,013 | 3,100,000 (over WFcommon's 1M: the prologue, the allocation and the loop body in one declaration; not split) |
| `Layout.FormEval.epi`, `mono_step`, `tail_step` | 47,833, 22,586, 17,901 | default |

Builds (module only, after the slot wait): `Claim` 31 s, `ClaimsFrom` 16 s, `Shifted` 97 s, `FormEval.Parts` 4 s.

## 3. Fuzzing

- **Capture** (`capture_b1.py`, `contracts/bus_b1.py`): every dynamic call on the 12 fixtures, honest, flipped and truncated, plus one random stream flip each (72 runs, seed 9302): 0 failures; stop hooks exact. Mutations caught: `b1-claim-value` (8 of 8), `b1-shift-nobeta` (8 of 12; the other 4 are the count side's empty fingerprints, where nothing is stored), `b1-form-first` (171 of 660), `b1-trymap-swap` (4 of 4).
- **Random states** (`fuzz_b1.py`, new, for the states the fixtures never reach: near-full heaps, failed allocations, panicking index checks, empty slices with dangling pointers): 3000 cases per function (seed 9401), 0 failures: claim (76 stops), claims_from (163 stops), shifted (101 stops), constraints (15 stops without room, 669 stops with `Fail`), form_eval (910 stops with `Fail`). It checks the post against a Python reference, the frame against `HeapW` (`StackW` for `form_eval`), the exact stop, `used` never falling, and the claim's provenance. Mutations, each caught: `post-off` (a perturbed reference) and `stop-loose` (no stop accepted), 200 cases each per function (`run_fuzz_b1_*_mutation_*_940{2,3}.log`). `try_map` has no random-state mode (its two inlined closure-0 copies are `claim`'s code; its panics are the bounds checks `constraints` and `form_eval` exercise): see "Where to look hardest".
- A first `fuzz_b1.py` run reported frame failures that were the harness's own: its heap generator could make a hole overlap a block in use. Fixed before the logs committed.

## 4. Not done

- **`TryMapC`** (121 instructions, two inlined closure-0 copies): not proved. One executor run over the whole function exceeds 8M heartbeats; it must be cut into `run` (entry to labels 27 and 78), `z` (the empty `memory_low` to `ret`), `nz1` (label 27 to the second allocation, pc 102) and `nz2` (pc 102 to `ret`), with a cut predicate at pc 102 carrying the first claim's block, `AllocAt g' (nb0 :: live)`, the saves and the frame. The second allocation needs `allocate_first_fit`'s contract at `g'.list.holes`, so the executor must restart there. The draft (`wip/TryMap.lean`) proves the first allocation's precondition, its `Err` stop and the first `memcpy`'s precondition.
- **`ConstraintsC`** (186 instructions, six `clmul` calls): not proved. The draft (`wip/TableConstraints.lean`) proves the non-`JUMP` path, the three panicking checks (`Fail`), the column loads' windows, and the helpers `fin3`, `evecAt_fin3`, `jump_limbs`; 25 goals after the `clmul` calls remain. Obstacle: column 13's high limb (`x9`) is loaded after a store to `sp + 8`, and every rewrite of that read back to the entry memory hit maximum recursion; with it, the four stored words close by `field_norm_b1` and `ac_rfl` as track F's `EMul` does.
- **`FormEvalC`** (834 instructions): the inlined product block (`MulBlock`, labels 85 to 810, about 725 instructions) is stated, not proved; its middle (about 490 instructions) keeps partial sums of three interleaved `clmul_low`s in registers and spill slots, so its cuts must name those sums as Model expressions (a GF(2) dataflow analysis identified them: `scratchpad/fe/`). Also open: the prologue (labels 0 to 60), the term head, the term-loop induction, `total`, `total_image`.
- **`Shifted.run` above 1M heartbeats**: split at the loop head as `StackedOpening/Loop.lean` does.
- **Shared helpers not moved**: `Shifted.lean`'s `readAtH_keep` and `hdr` lemmas, and `Claim.lean`'s `fin`/`claimAt_fin`, are general enough for `Shared/`.

## 5. Where to look hardest

- `SliceAt`'s `n = 0` arm allows any pointer: right for the code (no read, no copy) and needed for the count side; check that no `Post` reads it.
- `ShiftedC`'s and `ConstraintsC`'s `ReadAtH`: the slice, `beta`, `self` and the columns must not lie in the free heap, or the new block could overwrite them before they are read; `ReadAtH` excludes that (caller's stack or a block in use).
- The pending copies (2.6): if F changes `ClmulC` or its helpers, `Layout/Pending.lean` and `FieldPending.lean` must follow.
- `FormAtH` is mine until L freezes theirs; the term layout (`VecUsizeE`) is read from `GenF.Layouts`, but L may name the pieces differently.
- `TryMapC` is fuzzed only on the fixtures (22 calls, `memory` always two elements, no failed allocation): its `Fail` arm and its stops are exercised by no run and not yet proved.

## 6. Amendments after review wb1 (`review-wb1.md`), on `formal/rv64mc-faithful-wb1b`

The image theorems and the six contracts stand unchanged. Fix commits, for merging into `wb1`: `a3c2d25e0` (R1-10: helpers to `Shared/Lemmas/Store.lean`, `subK` to `toNat_neg`), `75c307003` (R1-5, R1-11), `df2f7b666` (R1-3, R1-6, R1-7, R1-8), `6010c2a6cc` (R1-1, R1-2, and the `FormEvalPre` alignment change below); this amendment is in the defence commit of wave B1b.

- **R1-1 (major), `MulBlock` false as stated.** `MulBlock` (`FormEval/Cut.lean`) takes `Rd env top` for both words of the column element; `mono_step` passes `rd0`, `rd1` (`6010c2a6cc`). `cut_form_eval.py` (new) runs `Form::evaluate` from random forms and checks every cut predicate at its pc: seed 9501, 2000 forms, 0 failures, 823 states with the column in the spill slots now excluded by `Rd`; the old `MulBlock` (mutation `mulblock-no-rd`) fails 194 times, 48 of them its conclusion. `MulBlock` itself is now proved (`46f6ae77c0`, wave B1b).
- **R1-2 (major), `HX` unreachable on the empty form.** `HX` asks only `Saves` (the thirteen saves `epi` reads, `Consts.saves`), so the empty form, which jumps to 812 at instruction 21, reaches it; `cut_form_eval.py` checks `HX` on 536 empty forms (`6010c2a6cc`).
- **R1-3 (major), `TryMapC` fuzzed without a random-state run.** The reviewer's `try_map` mode is committed in `fuzz_b1.py` (`df2f7b666`): seeds 9501 and 9511, 5000 cases each, 0 failures (`run_fuzz_b1_try_map_95{01,11}.log`: about 600 returns, 45 stops without room and 4100 stops with `Fail` per seed); with the other modes at seed 9601 (3000 cases), 0 failures. `TryMapC`'s `fuzzed` is now backed by fixtures and random states.
- **R1-5.** `FieldPending.lean` now names the state of F's branch it copies (introduced at `88747d58a`, `eMul_eq_halves'` and `stackW_sub` from later F commits, `frameW_of` kept), not "verbatim from one commit"; `Pending.lean`'s `ClmulC` is verbatim from `ed4b1d0c9` (checked against F's file). Both stay: the `Table::constraints` and `Form::evaluate` proofs of wave B1b import them.
- **R1-6.** `fuzz_b1.py`'s `check_new`: on return `used` grows by exactly `P`, every returned block is fresh (apart from each block in use at entry and from each other) and ends at most `tau + D`; applied in `try_map`, `claim`, `claims_from`, `shifted`, `constraints`.
- **R1-7.** `t_claims_from` builds two genuine claims (each point empty, or a `Vec<E>` owning a block in use) with the slot apart from the array; `t_claim` varies the empty point's pointer (8, 16, 0, the stack, the heap).
- **R1-8.** Mutations `frame-tight` (the slot dropped from the write set) and `prov-live` (the returned blocks counted as in use at entry), caught in every allocating mode (`run_fuzz_b1_*_mutation_*_9602.log`); for `form_eval`, which neither allocates nor writes outside its stack, both are vacuous by design.
- **R1-9.** `RdH` versus F's `ESliceH`: F's predicate is not in this base; the reconciliation is the lead's at the merge (`FormEvalC`'s column can take `ESliceH` there).
- **R1-10.** `subK` removed (it was `Heap/Step.lean`'s `toNat_neg`); `le_alignSize` lives in `Shared/Lemmas/Copy.lean` (the other five copies are outside this wave's files, for the lead); `shl4`, `disj_head`, `copy_elems`, the claim's stores, the `Vec` header's stores and `readAtH_keep` moved to `Shared/Lemmas/Store.lean` (`a3c2d25e0`). Not moved: each proof's `mem0`/`mem0_frame`/`affR`, because each function saves a different number of registers at different offsets and allocates a different size; a generic `saves top [(offset, value)]` and `affArgs slot self size` with one frame lemma is the proposal, best done by the lead when the next tracks' copies are known.
- **R1-11.** The `status.md` rows of `TryMapC`, `ConstraintsC`, `FormEvalC` name `TryMapFail`, `ConstraintsFail`, `FormFail` (`75c307003`).
- **R1-13.** Section 1's table should read `fixtures only` for `try_map` before `df2f7b666`; section 2.6's "verbatim" is corrected as in R1-5; `Form::evaluate`'s parts are amended as in R1-1 and R1-2.
- **R1-14.** `FormEvalC`'s `total` (wave B1b) states in its docstring where `cols.length < 2^28` comes from (the column's `RdH` range, bounded by the stack window or the heap's end).
- **R1-4.** `Shifted.run` is split (`86dc49f2d`, wave B1b item 1): `run` 191,930, `step` 921,086, `exitT` 111,414 heartbeats.

### Frozen statement changed (approved by the lead)

`FormEvalPre` (`Layout/FormEval/Defs.lean`), the `Form`'s blocks. Before:

```lean
    (∀ b ∈ bs, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top) ∧
```

After (`6010c2a6cc`):

```lean
    (∀ b ∈ bs, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0) ∧
```

Why: `getMem` is a map keyed by address while an 8-byte load reads the aligned doublewords around its address, so at a misaligned buffer `FormAtH`'s `getMem` facts say nothing about what the code loads. Counterexample: the terms' buffer at `0x20000004`, one term with an empty monomial and coefficient `c`: `FormAtH` holds with `getMem (ptr + 24) = c.1`, the code's load at `ptr + 24` reads `mem 0x20000018` and `mem 0x20000020`, and the post fails. Callers have the alignment from `Canon.block` (every block in use is 8-aligned). Track L, which owns `FormAtH`/`TermAtH`, must carry it over (the lead tells L). The other five contracts were checked against the alignment and `OffFree` rules (`dd4323aa8b`) and the three T2 rules (`809c8ccdac`) and are unchanged: every doubleword-read buffer states `% 8` (directly, through `ReadAtH`/`SliceAt`, or for `try_map`'s `memory` through its blocks being in use); every region written or read across an allocation is on the caller's stack (above the allocator's static) or inside a block in use; the bottom-tested loops (`from_iter`, `Form::evaluate`'s two) are entered only after their emptiness tests; no B1 function updates a structure in place, and the frames (`HeapW`) keep every input the caller passes on.

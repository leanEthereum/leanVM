# Review of wave B2's `verify_bus_balance` contract and frozen cuts

Worktree `/home/devops/leanEthereum/leanVM-t12`, branch `formal/rv64mc-faithful-wb2`, commit `3561573e28`. Read-only review by reading: no Lean was built and no fuzz was run. Paths below are relative to `formal/rv64mc/`; `Defs` is `Rv64mcFaithful/ProofF/Bus/VerifyBusBalance/Defs.lean`, `Cut` is `.../VerifyBusBalance/Cut.lean`, `twin` is `campaign/faithful/contract-fuzz/contracts/bus_b2_cuts.py`. Labels are the map's (`scratchpad/run-wb1/map/vbb.ann`). Register and slot liveness was computed with `scratchpad/review/vbb/live.py` over `vbb.ann` (a backward dataflow, conservative at calls) and each item below was then confirmed by reading the listing.

## Verdict

The contract (`Pre`, `Post`, `Fail`, `vbbP`) is right in substance and needs three additions (M4, M5, M6). The cut families do not fit: their `frame` field is false at every label (C1), and each state cut is too weak for the part after it (M1, M2, M3). The cuts must change before any part is proved from them, which means a second statement review.

## Critical

### C1. `frame` is false at every cut, and the twin cannot see it

- Where: `Cut:73-78` (`VW`), `Cut:99, 117, 143, 156, 174, 192` (the `frame` fields), `Cut:5-6` ("`R0` and `m0` are the entry's registers and memory").
- Fact: the prologue stores `ra` and `s0..s11` at `sp + 0x5c8 .. sp + 0x568` (labels 1 to 13). `VW`'s stack clause stops at `a < sp + 0x568`, and no other clause covers those 13 words (the slot and the transcript are at or above the entry `sp` by `DstOk`, or in the heap). So `FrameW (VW ..) m0 m` asks `m.getMem (sp + 0x5c8) = m0.getMem (sp + 0x5c8)`, which fails whenever the entry memory did not already hold `ra` there. `Pre` says nothing of those words, so the field is false on ordinary states, the fixtures included.
- Why the fuzz passed: `capture.py:212` skips `on_write` for addresses in `[wlo, whi)`, and `capture.py:355` sets that window to `[STACKLIM, entry sp)` of the top frame. Every write below the function's entry `sp` is untracked, so `twin:225-249` (`frame_write_ok`, `install_write_log`) never sees a stack write. The twin's `frame` checks only the heap, static, slot, transcript and caller-stack clauses; the `0x568` boundary is unchecked.
- Consequence: no part ending at a frozen cut is provable. Separately, the saved words are what the epilogue (254 to 266) restores, and no cut states them, so the return could not be proved either.
- Fix: make `VW`'s stack clause `a.toNat < (R0 .x2).toNat` (the whole frame), and add a `saved` field in the shape of `BytecodeNew/Cut.lean`'s `Saved sp R0 M`: the 13 words at `sp + 0x568 ..` hold `R0`'s `x27 .. x8` and the return address. Twin: check the 13 words at every cut.

## Major

### M1. Every state cut omits registers and frame slots the next part reads

`FrameW` over `VW` preserves no slot below `sp + 0x568`, so a slot a later instruction loads must be a field. Missing, per cut (first reading label in brackets):

| cut | missing registers | missing slots |
| --- | --- | --- |
| `Grd` (71) | `x26` = `ALLOC` [73, 83, 91]; `x21`, `x19` = push ptr, len [spilled 950, 951, read by the sides at 2752, 2754]; `x20`, `x18` = pull ptr, len [682, 541]; `x24`, `x22` = count ptr, len [668, 604] | the three `BusLayout`s at `0x218`, `0x250`, `0x288` |
| `Wts` (534) | the same seven | `0x150` = `ALLOC + 8` (stored 77), the layouts |
| `Gkr0` (619) | `x26` [622, 632, 636], `x19`, `x20`, `x21`, `x24` | `0xf0`, `0xe8` = `count` (stored 594, 595, before the cut; `GInv.count` needs them and nothing stores them again), `0xd0` = count len, `0x108` = pull len, `0x150`, the layouts |
| `GInv` (686) | `x9` = the transcript [688 to 702 load through `x9`; true on entry by 681 and on the back-edge by 2012], `x26`, `x19`, `x21` | `0xd8` = the static bound tested at 710 to 713 (without it the `capacity_overflow` branch 2095 cannot be refuted); the product's constants `0x48`, `0x50`, `0x58`, `0x60`, `0x168`, `0x170`, `0x178`, `0x1d0`, `0x1d8` (stored 652 to 685 before the loop, loaded 955 to 1660); `0x90`, `0x98` = count ptr, pull ptr (reloaded 2000, 2047); `0xd0`, `0x108`; `0x150` (every `deallocate` in the loop); the layouts |
| `GkrOut` (2071) | `x9` = the transcript [2112 reads `checked` through it, 2131 passes it], `x19`, `x20`, `x21`, `x24`, `x26` | `0xd0` [2075], `0x108` [2767], `0x150` [2082, 2119], the layouts [188 to 250 on the `Err` exit, 2756 to 2780 for the sides] |

- Failure: part B2 (71 to 97) cannot give `allocate_first_fit` its `a1`; B9 cannot reach `GInv.count`; B10 cannot read the transcript; B23 cannot test `checked` or free anything.
- Fix: add the fields (a `LayoutRegs` sub-structure for the six layout words, `alloc : regs .x26 = ..`, `allocHl : m.getMem (sp + 0x150) = ..`, the constants as one `GkrConsts` structure), and their twin checks. `Cut`'s structures have no `Link` parameter, so `ALLOC` needs one or an `env.alloc.heap`-based statement.

### M2. The cuts carry no heap state a part can use

1. No live-set equation. `live` is a free parameter constrained only by membership (`BufLive`, `WeightsAt`). The final post needs `live'.Perm (bufs ++ live0)` and the `Err` post `live'.Perm live0`, so each cut must say `live.Perm (<layout blocks> ++ <weights> ++ <values> ++ <point> ++ live0)`. The twin can check it against the shadow heap.
2. No `BusLayout` representation (`PVecAtH` of `busLayoutRust`'s placements and the capacities `BusLayoutPost` pins) at `0x218`, `0x250`, `0x288`. The map's part table names it as `Grd`'s content; the Lean omits it.
3. No alignment. `BufLive` (`Cut:85-86`) and `WeightsAt` (`Cut:110-112`) give no `ptr % 8 = 0`, and `AllocAt` does not give it for a live block (it comes from the allocation site, `Heap/Step.lean:376`). `PolyEvalC`'s `ESliceH`, `Framework`'s `EVecRd`, `Claim`'s `SliceAt` and F3's `MultilinearEvalEPre` all ask it. The twin's `e_at` (`twin:372-374`) does check `a % 8 == 0`, so here the twin is stronger than the Lean.
4. `BufLive`'s `cap = 0` disjunct admits a nonempty list with no buffer (`values` has three elements). It should be `(cap = 0 ∧ n = 0) ∨ (block ∈ live ∧ n ≤ cap ∧ ptr % 8 = 0)`.
5. No `proofAddr m ta = proofAddr m0 ta`. The transcript is in `VW`, so the frame does not give it; every transcript callee's `TranscSlotPre` (`ReadOk`, `OffFree`, `Apart` of the proof) and the final post need it. The twin's `tr_at` checks `q == s.q`; the Lean has no such conjunct.
6. No budget. Nothing bounds the heap top at a cut, so `Room` for the next callee cannot be derived from `Room` at `vbbP`. Define prefix budgets now (`gkrP depth 0 - gkrP L plen` at `GInv`), with the lemma that they sum to `vbbP`.

### M3. The front is not closed: no cut for any `Err` or abort exit, and the K2 rule is unmet

- `GkrOut` is true where reached: label 2071 is entered only from 2069 (the loop done). The test at 2076 (`point`'s capacity against `usize::MAX`) is the inlined callee's `Result` niche and always passes there. The `Err` exits never pass through 2071; they go to 2078, 2083, 2355, 2461, 2482, 2540, 2551, 2603 and 186. This matches the 21 of 24 hits.
- Parts B1, B8, B10, B12, B20 and B21 exit to those labels, and no predicate exists for them (the map's `ErrOut`, `ErrG`, `ErrC`, `ErrCh`). The front's parts cannot be stated yet.
- WFcommon's K2 rule asks for a mutation of a `Pre`, a stop and an error cut. There is no `Pre` mutation for `vbb`, the stop mutation is not caught, and there is no error cut.
- `MlCall` is a call-site side condition, not a state cut (no Model state, no transcript). That is fine as long as B21 stays one part. It covers only the two apartness conjuncts of F3's `MultilinearEvalEPre` (`wf3` `f671125ee2`); `SlotH`, `ESliceH` and `KeptH` must come from the surrounding state, which needs M2.3.

### M4. `Post` does not pin `claims`' capacity

- Where: `Defs:168-175` (`BusResultAtH`, `∃ cap` inside `VecAtH`), `Defs:291-293`.
- `walk` grows the returned vector: `crates/verifier/src/lib.rs:336-372` (`claims.extend`, `claims.push`). WFcommon (L1) asks a pinned capacity for a buffer a caller grows, or `walk`'s geometric budget (`cS8`) has no starting point.
- The code leaves capacity 4 (`From<[_; 2]>` gives 2, `grow_one` at 2474 gives 4, the second push fits).
- Fix: add `m'.getMem (regs .x10 + BusResult.claims + Vec.cap) = 4` to the `some` branch, and check it in the twin's `post`.

### M5. The Rust-only panics have no stated Model lemma, and the ledger omits them

- `Fail` itself reads correctly against `bus.rs`: each disjunct is a panic of the code, guarded by the success of every earlier step, and `Post` carries `¬ Fail`. I found no state where `Fail` holds and the code returns, and none where the code panics outside `Fail` under `Pre` (the `eq_above` slice is excluded by `Pre` plus `Returns.gkrLoop`'s length).
- The docstring's exclusions (`Defs:17-35`) are prose. `Obligations/Defs.lean` states only `LayoutBlocksObligation` (owner below 6, monomial indices, padding length), `EvaluateNewObligation` and `NextScalarsLengthObligation`. Not stated anywhere as a proposition:
  - `sw.length < b.coordinates.length` (at most 16 coordinates on push and pull, exactly one on count);
  - `Pre`'s third depth conjunct for pull and count blocks (`Defs:268-269`), which rests on "every table has a push flush";
  - `l.tables.length = 6`, the GKR point's length and the three tree values (the lemmas exist as `Returns.gkrLoop`, but nothing ties them to `Fail`).
- `status.md:92` describes `Fail` as the absorb panics, the `dot` and `eq_eval` lengths and `Bytecode::evaluate`'s, and leaves out every `getD`/`take` panic.
- Fix: state one obligation, `VbbNoFailObligation`: for `buildLayoutRust .. = some l`, `newRust .. = some bc`, `t.Inv` and `t.sponge.ground = none`, `¬ VerifyBusBalanceFail l bc t`; and a second for `Pre`'s three depth conjuncts. List both in the status row.

### M6. `vbbP` is complete, but its bound is owed

- Every allocation is charged. I matched the 53 allocator sites and each allocating callee against `vbbP`'s terms: the three `bus_layout`s, `weights`, the first `values`, each layer (`equalities`, `sumcheckP`, `children`, three `collectP`, `products`, `y`, `values`, three `multilinear_eval` copies, the concat), `memory`, `try_map`, `From`, the `claims` regrowth, the two `claim`s, the bytecode sumcheck, `bytecode_point`, `eq_kernel`, `evaluateP`, both fingerprint vectors, both `from_elem`s, and per side the selectors, `shifted`, the blocks and `totals`. All use `alignSize` or a callee's `P`.
- Regrowth is `growsP`/`capTo` with `max (2 c) 4`, which is `grow_amortized` for 40-byte elements. The entry capacity 0 is justified: `FromElemFormPost` gives 0 for the clones and the element's own for the third, and the element is `Form::default()`.
- It is satisfiable at the fixtures (277,400 to 334,888 bytes in `run_capture_b2_cuts_9801.log`).
- Owed:
  - `vbbP_le` at the allowance (`waves.md` section 6: `cA`, `cB`, three `cS`). `LayoutBounds` alone gives `logBytecode ≤ 30`, so `evaluateP bc (logBytecode + 4)` reaches 16 MiB against `cB`'s 4 MB; the bound needs `main`'s `k ≤ 23` hypothesis.
  - The shape lemma behind `blockBuildP`'s weight 0: `add_scaled`'s monomials, lengths and `monoCost` do not depend on the weight. True of `addScaledRust` (no zero term is dropped), not yet stated.
  - A capacity-exposing forms predicate for the side cuts: `FormVecsAtH` hides the terms' capacities that `blocksP` tracks in `fc.2`.

## Question (c): the stop side, and the states to construct

Reading `Fail` against the code, only one disjunct is reachable under `Pre`: `grindFail bits t` at entry, when the sponge holds a ground challenge, the stream has a scalar and `busGrindingBitsRust depth ≠ 0` (depth at least 4). Every grind inside the function after it is zero bits (`grinding_bits` of 2, of at most 4, of at most 5), the first `sample` clears `ground`, so every later `nextScalarFail`, `nextScalarsFail` and `sumcheckFail` is dead; the three inlined assertions (2539, 3503, 3555) exist but cannot fire. The index disjuncts need an ill-formed layout. The track must construct, by patching the fixture's state at the call's entry:

1. `ground = Some`, a scalar left, depth at least 4: the run must stop with `a0 = 2` inside the call at 183. This is the state that catches `vbb-stop-loose`.
2. The same with the stream exhausted: `Err`, no stop (`grindFail`'s `isSome` conjunct).
3. `ground = Some` with depth 2 or 3 (a small constructed layout): no stop, and the first weight is the ground challenge.
4. A block whose `owner` is `tables.len`, once per side: stops at 3574 or 3579.
5. A push block with 17 coordinates and a count block with 2: stop at 3556.
6. A coordinate monomial index at its table's padding length: stop inside `Form::evaluate`.
7. No `Room`: `τ` close to the heap's top, so that each of the inlined allocations (79, 628, 2960 to `halt` 3563) and one callee allocation fails; and a state with `Room` exactly at `vbbP` that must not stop.
8. `checked = false`: no fixture runs a replay, so 939 to 1809, 2112 and R18's skip are unreached, as are the cuts on that path.
9. Each `Err` exit other than `GkrLayer`: the stream cut at each read (`shared`, `count`, each layer's sumcheck and children, `memory`, `memory_final`, `bytecode_final`, the share, the bytecode sumcheck, `bytecode_value`), `count = 0` checked (2115), `BytecodeShare` (2517), `BytecodeValue` (3504), and `evaluate`'s size `Err`.

Depth 0 is impossible under `Pre` (three framework sizes give depth at least 2), so labels 65 to 70 and 2097 to 2102 are dead; the parts need that lemma or must stay generic.

## Question (d): conflicts with the cuts still to come

- `GkrSlots` cannot be reused after the GKR: `res` moves from `x25` to slot `0x10` at 2338, and `x27` becomes `ALLOC + 8` at 2791. The later cuts need their own slot structure.
- The map's section 2 is wrong for two post-GKR rows: `0x140` holds the values' pointer (stored 1947, reloaded 2066, the tree values from 2125), not `point`'s length; `point` is copied to `0x2d8`, `0x2e0`, `0x2e8` at 2106 to 2109. So 3467 frees the tree values and 2397 frees `point`. `GkrOut.count`'s slot `0xf0` is overwritten at 2124.
- The side cuts must carry the forms' blocks' `Nodup` (for `AddScaledPre`'s `own.Nodup`) and tie each terms capacity word to `fc.2`.
- Nothing else in the frozen part constrains the later cuts, once M1 and M2 are fixed; fixing them changes every frozen structure.

## Minor

- m1. `memory.length < 2` (`Defs:136`) precedes the two `nextScalarFail`s, while the code indexes `memory` after both reads. Dead by `NextScalarsLengthObligation`; move it after `bytecodeFinal` for exactness.
- m2. Twin gaps: `post` drops the proof's blocks (`twin:331`), so `TranscriptAtH`'s `bs` is unchecked there; `vbb_read.py` never checks `len ≤ cap`; `model` and `lens` are constant `True` (the first is covered by the early return, the second is vacuous by construction).
- m3. Leaf counts do match, as the commit says: `Grd` 10, `Wts` 12, `Gkr0` 14, `GInv` 17, `GkrOut` 16, `MlCall` 6. The match is by name; C1 and M2.3 show two fields where twin and Lean differ in strength.
- m4. `GInv`'s `model` (membership in `gkrHeads`) is enough to continue, with two lemmas to write: a head's loop value is the root's, and a head's step failure is `gkrLoopFail` at the root.

## What holds

- Contract shape: `ContractXTH`, exact stop, `P = D = vbbP`, `own = []` (so `own.Nodup` is moot).
- Two-sided post: tag pinned both ways (the `Ok` tag by `VecAtH`'s capacity bound), `¬ Fail` in the post, `Err` exactly on the Model's `none`.
- Windows: `ReadAtH` for the layout and the bytecode, every inner buffer a block in use and 8-aligned, `ReadOk` for the proof.
- Written regions: `DstOk`, `OffFree`, alignment and apartness for the slot and the transcript through `TranscSlotPre`; the layout, the bytecode and their blocks apart from both.
- Chaining: the transcript's `proofAddr` is restated; the layout and bytecode are kept by the frame (`KeptH` plus apartness), so `walk` can re-derive them.
- `BusLayoutC`, `SelectorsC`, `EvaluateC`, `TryMapC`, `ClaimC` preconditions are derivable from `Pre` with the Model's length lemmas.

## To change

1. C1: `VW`'s stack bound and a `saved` field; twin check of the 13 words.
2. M1: the missing registers and slots in `Grd`, `Wts`, `Gkr0`, `GInv`, `GkrOut`, with twin checks.
3. M2: live-set equation, `BusLayout` representations, alignment and the `cap = 0` case in `BufLive`/`WeightsAt`, `proofAddr`, prefix budgets.
4. M3: the `Err` and abort exit predicates of the front; mutations of a `Pre`, the stop and an error cut; the unit states of question (c).
5. M4: pin `claims`' capacity at 4 in `Post`.
6. M5: `VbbNoFailObligation` and the `Pre` obligation as Lean propositions; correct `status.md:92`.
7. M6: `vbbP_le` with the `k ≤ 23` hypothesis, the weight-independence lemma.
8. m1, m2, and the map's section 2 rows for `0x140` and `0x2d8` to `0x2e8`.

# Round 2

Commit `be3f8eba46` on `formal/rv64mc-faithful-wb2` (t12). Read-only, by reading the Lean, the committed twin (`git show be3f8eba46:.../bus_b2_cuts.py`; the working copy of that file has later uncommitted edits by track B, which I did not review), the committed logs, and the liveness script over `vbb.ann`. I built nothing and ran no fuzz: the `.olean`s of `Cut`, `Defs` and `Obligations/Defs` in t12 are newer than their sources, which I took as the build evidence.

## Verdict

Round 1's items are closed except for three additions below (R2-1 to R2-3). The front cuts do not fit yet: two `Err` cuts lack words their own parts read.

## Round-1 items

| item | state | note |
| --- | --- | --- |
| C1 | closed | `VW`'s stack clause is `stackLimit ≤ a < R0.x2` (`Cut:85-90`); `Saved` (`Cut:93-98`) matches the prologue word for word (labels 1 to 13: `x1` at `0x5c8` down to `x27` at `0x568`); `Fr` carries it at every cut. The worker's claim that `capture.py` needs no change is right: the untracked window is `[STACKLIM, entry sp of the top frame)` (`capture.py:212, 355`), which is inside `VW`'s stack clause for `verify_bus_balance` and for every callee, so no untracked write can falsify `frame`; the saved words are read back by `peek` at every cut (`fr_fields`). |
| M1 | closed for the state cuts | Every register and slot live at 71, 534, 619, 686 and 2071 that the next part reads is a field (`LayoutRegs`, `alloc`, `GkrSlots.push`, `.lens`, `Gkr0.ptrs`, `.count`, `GkrConsts`, `GInv.ptrs`, `.tr`). `0x158` is rightly absent at `GInv` (the layer is in `x12`, stored at 687). Not closed for the `Err` cuts: R2-1. |
| M2 | closed | `HeapAt.perm` is the live-set equation, `BusLayoutAtH`/`LayoutsAt` the three layouts with both capacities, `BufLive` and `WeightsAt` carry alignment, `cap = 0` forces `n = 0`, `Fr.proof` is the `proofAddr` equality, `HeapAt.budget` the top bound against `τ0`. The twin checks the same (`heap_fields`: no repeats, disjoint from the entry's set, set equality, `hi ≤ tau0 + spent`). One restatement advised: R2-3. |
| M3 | partly | `ErrOut` (186), `ErrG` (2078), `ErrG2` (2083) and `ErrL` (2355, 2461, 2482, 2603) are written and each is reached by a constructed state. So 186, 2078 and 2083 are covered and need no further cut. `layerErrRest` matches the frees after each label, block for block. Two words are missing: R2-1. |
| M3, 2540 and 2551 | claim holds, with a debt | They are the `Err` exits of the layer's `multilinear_eval` calls (from 1866, 1935, 1945). The Model has that failure (`TM.ofOption (children.mapM ...)`, `Model/Bus.lean:51`), and it cannot happen: each child is `nextScalars (1 <<< step)` and `y` is `samples step`. So they are dead under `Pre`, but not syntactically: part B21 has to refute the three branches, which needs the child's length `2^step` and `y`'s length `step` in its entry cut (`Ys`), `NextScalarsLengthObligation`, and a lemma that `multilinearEvalRust child y` is `some` at those lengths. `MlCall` does not state `mle.length = 2 ^ pt.length`; adding it there is the cheap place. |
| M4 | closed | `Defs:294-295`; the twin checks the word (`post`: `peek(res) != 4`), and `vbbP` charges the growth from 2 to 4. |
| M5 | closed | `VbbNoFailObligation` and `VbbPreObligation` are stated (`Obligations/Defs:76-91`), `status.md:92` lists the `getD` and `take` panics. `VbbNoFailObligation` needs no link between `words` and `len`, since `EvaluateNewObligation` already holds for every point. Minor: R2-5. |
| M6 | listed open, as agreed | `vbbP_le`, the weight-independence lemma and the forms-capacity predicate are on the map's open list. `VbbPSplit` is a `def : Prop`: R2-4. |
| (d) | closed | Map section 2 now has `0x140` as the values' pointer (1947, 2066, tree values from 2125), `0x2d8..0x2e8` as the copy of `point` (2106 to 2109), `0xb8` as the values' capacity. All three agree with the listing. |
| m1 | closed | `memory.length < 2` follows the two `nextScalar`s (`Defs:139`). |

## New findings

### R2-1 (major). `ErrG` and `ErrL` omit words their parts read

- `sp + 0x150` (`ALLOC + 8`) is loaded at 2082 (to `x10`, which `ErrG2.a0` then states), 2355, 2464, 2490, 2514, 2595, 2607, 2620, and is `deallocate`'s `a0` at every free of the layer's blocks. `deallocPreC_of_allocAt` needs `(regs .x10).toNat = env.alloc.heap + 8` (`Alloc/DeallocateDefs.lean`, `hself`). `ErrCommon` has only `x26`; neither `ErrG` (`Cut:347-351`) nor `ErrL` (`Cut:381-385`) states the slot. From `ErrG` the part to 2083 cannot establish `ErrG2.a0`; from `ErrL` no free's precondition can be met.
- `x14` at 2603 and 2482: the first free after 2603 passes `x14` as the block's address (2609), while `layerErrRest` names that block by `sp + 0xe0`. `x14` equals that slot on every way in (827 before 830, 930 before 936, 2565, 2583 or 2599 on the fall-through from 2461 and 2482), but `ErrL` does not say so. At 2482 the same register reaches 2609 unchanged when no child has a buffer to free.
- The twin checks neither, so the fuzz is silent.
- Fix: add `alloc8 : m.getMem (spOf R0 + 0x150#64) = allocW env + 8#64` to `ErrG` and `ErrL`, and to `ErrL` `x14 : lbl = 2603 ∨ lbl = 2482 → regs .x14 = m.getMem (spOf R0 + 0xe0#64)`; add both to `cut_err_g` and `cut_err_l`.

### R2-2 (major, tracking). The front's interior cuts are neither written nor listed open

Map section 5 cuts the front at `Smp k` (269, 380, 476), `Sc` (766), `Ch j` (851), `Chk` (937), `Prod c k` (1013), the product's intermediate words (1141 to 1653), `Prods` (1778), `Ys` (1843) and `Vals` (1946). None is in `Cut.lean` or in the twin's `CUTS`, and section 9's open list names only "the cuts after the GKR (from B24 on)". The written cuts depend on them: `ErrL`'s blocks, `x14` and the dead exits 2540 and 2551 are established from `Ch j`, `Prods` and `Ys`. Either write them in this wave or list them open with their owner. Also owed there: `0 < busDepth l` (the framework has three rows, so the depth is at least 2), which is what makes the depth 0 branch 645 to 2097 dead; that branch joins at 2103 and bypasses `GkrOut`, so without the lemma it needs a cut of its own.

### R2-3 (minor). `GInv`'s budget uses truncated subtraction

`Cut:295-296` spends `... + (gkrP (busDepth l) 0 - gkrP L pt.length)`. It is inductive only if `gkrP L pt.length ≤ gkrP (busDepth l) 0`, which needs a lemma over `gkrHeads` (a head's point has `busDepth l - L` coordinates). Stating it additively needs no lemma: `∃ τ, HeapPre .. τ m ∧ τ + gkrP L pt.length ≤ τ0 + layoutsP l + alignSize (16 * e) + alignSize (3 * e) + gkrP (busDepth l) 0`. The twin's integer difference is already that form.

### R2-4 (minor). `VbbPSplit` should be a theorem now

Its left side is literally `vbbP`'s first six summands (`Defs:242-243`), so it holds by unfolding and `Nat.le_add_right`. Left as a `Prop`-valued `def` it can end up as a hypothesis of the parts.

### R2-5 (minor). Small mismatches

- `VbbPreObligation`'s fourth conjunct, `l.tables.length = 6`, is called a `Pre` conjunct in the docstring (`Obligations/Defs:25-26`), but `VerifyBusBalancePre` has no such conjunct (a wrong length is on the `Fail` side, through `forms[owner]`). Say it is for `VbbNoFailObligation`'s proof, or drop it.
- `fuzz_b2_cuts.py`'s `PROBES` names 2355 "next_scalar" and 2603 "sumcheck"; the listing and `Cut.lean` have 2355 as the sumcheck's `Err` (from 765) and 2603 as the first child's. The log lines carry the wrong names.
- The map's table gives different leaf and check counts per cut (22 against 16 at `Grd`). The text explains it; the by-name match of round 1 no longer holds one to one.

## The twin's `Pw` and the mutations

- `Pw` at 3156: correct by reading. The skip (3025 to 3153, `x22 = x21 = 1`) and the loop's exit (3152) meet at 3155, one instruction before the cut, and 3156 has no other way in. On the skip path `(x21, x21 xor x22) = (1, 0)` is `ONE`, which is `pad_low` of an empty point; `x13` is still the owner (the loop path reloads it from `0x180`), and `x10 = 16 * owner` by 3155. `log_rows = 0` is reachable under `walk` (five of the six floors are 0).
- Two gaps on `Pw`. No committed log shows the skip path taken (no probe at 3153, no constructed state with a one-row table), so the fix is untested as far as I can tell. And the twin states three fields, while 3157 reads `x12` (rows) and `x11` (log_rows) and the block loop keeps `x26 = ALLOC`, `x27 = ALLOC + 8`, which the loop path reloads (3149, 3150) and the skip path does not. Add those four to the twin before the Lean `Pw` is written, and a state that takes the skip.
- `cut-pw`: the commit message says it is caught, but no `*cut-pw*` log is committed; the other five are.
- `vbb-pre-tight`: caught (`pre_fail 1` on `layout_read` at `walk`'s call). It shows the `Pre` twin is evaluated on the real call.
- `vbb-stop-loose`: caught through the `ground` state (stop inside `grind_check` with `Room` and no Model failure reported). This closes round 1's question (c) for the stop.
- `cut-err`: caught at `ErrOut.tag`. `cut-errl`: caught at `ErrL.heap`, at 2482 and 2603 only; a run through 2355 or 2461 would complete it.
- `cut-saved`: caught at every cut the run reaches. The mutation adds a false equation to the check, so it shows the check is evaluated, not that a clobbered word would be seen; that follows from the `peek`s by reading.

## To change

1. R2-1: `sp + 0x150` in `ErrG` and `ErrL`, `x14` in `ErrL` at 2603 and 2482, with twin checks.
2. R2-2: write or list open the interior cuts of the front (`Smp k`, `Sc`, `Ch j`, `Chk`, `Prod c k`, `Prods`, `Ys`, `Vals`), with `0 < busDepth l` and the dead-exit lemma for 2540 and 2551 (and `mle.length = 2 ^ pt.length` in `MlCall`).
3. R2-3 to R2-5, the `Pw` twin's four words and a state on its skip path, and the `cut-pw` log.

# Round 3

Commit `de2ef88c11` on `formal/rv64mc-faithful-wb2` (t12), read with `git show` where the working copy differed (only the twin did). Scope: the R2 items and the new interior cuts. Checked by reading against `vbb.ann` with the liveness script, by the committed logs, by `lake build --no-build` of `Cut` and `Obligations/Defs` (up to date, rc 0) and by one scratch file under `lake env lean` (`#print axioms vbbPSplit`; `tablesRust.length = 6` by `decide`). I ran no fuzz.

## Verdict

Accept after fixes. The R2 items are closed. The new interior cuts are true on every run in the logs, but four things stop the parts between them from being provable: R3-1 to R3-4.

## R2 items

| item | state | note |
| --- | --- | --- |
| R2-1 | closed | `ErrG.alloc8`, `ErrL.alloc8`, `ErrL.x14` (`Cut:796, 832, 833`), mirrored in `cut_err_g` and `cut_err_l`. |
| R2-2 | written, not yet sufficient | `Smp`, `Sc`, `Ch1`, `Chk`, `Prod`, `Prods`, `Ys`, `Vals` exist with twins, each reached (fibonacci: `Sc` 124, `Ch1` 123, `Chk` 122, `Prod` 1368, `Prods` 115, `Ys` 120, `Vals` 120; `Smp` 1, 24, 24). See R3-1 to R3-5. |
| R2-2, 2540 and 2551 | closed | The map's argument is sound: `multilinear_eval` fails only on `point.len() ≥ 64` or `mle.len() ≠ 1 << point.len()`, `Ys` carries `ChildrenAt` (each child `2 ^ step` long, its length word too) and `y`'s length `step` at `sp + 0x1f8`, which is what 1855 and 1901 pass. `MlCall.mle_len` is stated, and its twin checks `x14 < 64` and `x12 = 1 << x14`. |
| R2-3 | closed for `GInv` | `GInv.budget` is `τ + gkrP L |pt| ≤ τ0 + gkrTop l`, inductive from head to head with no lemma. Not right inside the layer: R3-1. |
| R2-4 | closed | `vbbPSplit : gkrTop l ≤ vbbP l bc` is a theorem; its axioms are `propext`, `Classical.choice`, `Quot.sound`. |
| R2-5 | closed | The docstring, the `PROBES` names for 2355 and 2603, the map's counts. |
| `Pw` twin | closed | It checks `x12`, `x11`, `x26`, `x27`; the `one-row` state takes the skip (`p3153 1`); `run_fuzz_b2_cuts_mutation_cut-pw.log` is committed (121 catches at `Pw: low`). |

## New findings

### R3-1 (major). `LHeap.budget` cannot be re-established inside a layer

`Cut:606` keeps `GInv`'s bound, `τ + gkrP L plen ≤ τ0 + gkrTop l`, at every interior cut, "not tightened inside the layer". But `gkrP L plen` still contains the whole of `layerP L plen`, while the layer has already allocated part of it. From the previous cut a part knows only `τ' ≤ τ + D` for each callee (`HeapPost.hi_le`), so at `Sc` it can show `τ ≤ τ_head + allocP (24 * plen) + sumcheckP ..`, not `τ ≤ τ_head`. The twin passes because freed blocks are reused and the real top stays far below the worst case; no run shapes the heap to the bound.

Fix: give `LHeap` a `spent` argument, `τ + gkrP L plen ≤ τ0 + gkrTop l + spent`, with `spent` the prefix of `layerP`'s summands (`Defs:217-221`) used up to the cut: the equalities and the sumcheck at `Sc`; plus one `collectP` at `Ch1`; plus the children's buffer and two `collectP` at `Chk`; plus the products at `Prod` and `Prods`; plus `y` at `Ys`; plus the values and the three copies at `Vals`. Each prefix is at most `layerP L plen`, so `Room` for the rest and `ErrL`'s `vbbP` bound still follow, and the next head gets `GInv.budget` back by unfolding `gkrP` once. The twin's check becomes weaker and still passes.

### R3-2 (major). The interior cuts omit registers and slots their parts read

Neither the Lean nor the twin states these; each is read before it is written again (label in brackets).

| cut | missing |
| --- | --- |
| `LSlots`, for `Sc` to `Prods` | `sp + 0x78 = L % 2` (stored 748, read at 1810 for `step = 2 - (L & 1)`, on the checked and the replay path) |
| `Sc` (766) | `x16 = m[sp + 0x3c8]`, the pointer 767 stores to `sp + 0xe0`; `sp + 0xa8 = |pt|` (stored 763, `XAt` needs it from `Ch1` on, and `layerErrRest` at 2603); `x23 = 2 ^ step` [773, 782]; `x24 = 2^64 - 1` [781, 795, 807, 829] |
| `Ch1` (851) | `x18` = the child's capacity [858] and `x9` = its length [861], which the cut states only as `sp + 0x3c0` and `sp + 0x3d0`; `x8 = 1` [871, 885, 905]; `x19 = 0` [865]; `x22 = 2^64 - 1` [880, 921] |
| `Chk` (937) | `x22 = 3` [940, 941, 947, 949; the cut has only `sp + 0xc8`]; `x24 = 2^64 - 1` [942] |
| `Prod` (1013) | the loop's state: the cursor `x12` (the child's buffer plus `16 k + 8`) [1013 to 1015], the end at `sp + 0x180` [1775], `j` at `sp + 0x140` and `16 j` at `sp + 0x138` [989, 991]; the four masks in `x23`, `x22`, `x19`, `x8` [1017 to 1024] and at `sp + 0x1e0`, `0x1e8`, `0x1f8`, `0x1f0` [1135 on] (`x8` comes from rodata at 963, so its value needs the image's data fact); `x20 = m[sp + 0x1d0]`, `x25 = m[sp + 0x1d8]`, `x21 = 0xff0000` [1054 to 1107] |
| `Ys` (1843) | `x22 = 3` [1844, 1845, 1848, 1849, 1887] |
| `Vals` (1946) | `x8 = m[sp + 0x120]` (the old point's pointer, freed at 1980); `sp + 0x1f0 = 16 * step` (the size freed at 1994; `Ys` has it, `Vals` dropped it); `sp + 0x1e8 = 72` (stored 1847, read 2017) |

`Prod` is the worst case: without `j`, the cursor and the end it is not a loop invariant, whatever is decided for B15 to B19. Everything else each cut needs is there: `Fr` with `Saved` at every cut, `memSlots`' five spills (950 to 954, reloaded 1778 to 1782) for `Prod` and `Prods`, the allocator's two words, the transcript's address, the block lists.

### R3-3 (major, crosses to track T). The children's `Err` branches test a word `NextScalarsC` does not pin

After an `Err` from `next_scalars`, 828 and 829 load the result's second word (copied to `sp + 0x148`) and go to 2603 only if it differs from `2^64 - 1`; if it is equal, 831 to 835 continue to 937 with an empty children vector. 921 does the same for the later children (`x19`, the second word, against `x22`), going to 2482 or on to 931. `NextScalarsC`'s `Err` post is `ResultVecEAt .. none []`, the tag word alone (`Shared/Contracts/Transcript.lean:154-157`). So the part from `Sc` cannot refute the branch where the image carries on while the Model fails, and `ErrL` at 2603 and 2482 cannot be reached in the proof. The fuzz shows the image does take 2603 (4 times) and 2482 (once). Fix: `NextScalarsC`'s `Err` post also gives the second word (the error code, or at least `≠ 2^64 - 1`), with its twin; or B states the same as an obligation on T. The sumcheck's `Err` (764) tests the tag only and needs nothing.

### R3-4 (major, small). `0 < busDepth l` sits where the proof cannot use it

`VbbPreObligation` (`Obligations/Defs:89-94`) speaks of layouts `build_layout` made; `VerifyBusBalanceC` is for every `l` meeting `VerifyBusBalancePre`, which has no positivity conjunct (`Defs.lean` did not change in this commit), and the twin's `pre_fields` has none either. Inside the proof the depth 0 branch (645 to 2097, joining at 2103) is therefore open. It is not a general lemma: the depth is `log2CeilRust` of a 64-bit total. Fix: add `0 < busDepth l` to `VerifyBusBalancePre` and to `pre_fields`; the obligation then discharges it at `walk`, as it already promises. As an obligation it is honest, and in fact redundant there: `build_layout` checks `1 ≤ logMemory`, and the first conjunct gives `logMemory ≤ d`.

`l.tables.length = 6` is not an honest obligation: `buildLayoutRust` sets `tables := tablesRust`, and `tablesRust.length = 6` closes by `decide` (checked in scratch). Make it a lemma beside `buildLayoutRust` and drop the conjunct.

### R3-5 (minor). `Smp` has no cut at 284

The usual way from `Grd` takes the ground challenge as the first weight and goes 97 to 284, past 269 (fibonacci: 269 reached once, by `small`; 380 and 476 reached 24 times). The part from `Grd` then runs 71 to 97 and 284 to 379, about 123 instructions and 7 calls, and repeats what the part from 269 proves. Letting `Smp` hold at 284 with `k = 1` halves both. The three written cuts are sufficient as they stand: `one`, `buf`, `empty`, the layout words, and a budget that is exact (the weights are allocated at 79, and `duplex` allocates nothing).

## The fuzz

- Seed 9901: 72 runs, 24 calls, 0 failures, 0 cut failures.
- Constructed states: 26, 0 failures; `small` reaches `Smp 0`, `one-row` the skip at 3153.
- Mutations, all caught at their own field: `cut-smp` (49, `weights`), `cut-lsc` (102, `x`), `cut-ch` (123, `child`), `cut-chk` (`children`, also at every later cut that shares the check), `cut-prod` (344, `acc`), `cut-prods` (115), `cut-ys` (120), `cut-vals` (120), `cut-pw` (121), `cut-errl` (8; the commit says 2355 is now among them, which I did not recount).
- What the fuzz cannot show: R3-1 (no heap shaping) and R3-2, R3-3 (the twins mirror the Lean, so a word both omit is never tested).

## To change

1. R3-1: `LHeap` with the layer's spent prefix.
2. R3-2: the words in the table, in the Lean and the twins; `Prod`'s loop state first.
3. R3-3: the `Err` result's second word from `NextScalarsC` (track T), or an obligation for it.
4. R3-4: `0 < busDepth l` in `VerifyBusBalancePre` and the twin; `|tables| = 6` as a lemma.
5. R3-5: `Smp` at 284.

## Round 4 (commit `b6d51b1f34`, `formal/rv64mc-faithful-wb2`)

Reviewed the committed tree (`git show b6d51b1f34:...`); t12's working copy has 519 uncommitted inserted lines in `Cut.lean` (no deletions) and a modified twin, which I did not review. The 12 post-GKR cuts are out of scope. `lake build --no-build` reports `VerifyBusBalance.Cut`, `Obligations.Defs` and `Pending` up to date; a scratch `#print axioms` gives `layerParts_sum`: `propext, Quot.sound`; `vbbPSplit`, `tablesRust_length`, `buildLayoutRust_tables`: `propext, Classical.choice, Quot.sound`.

**Verdict: accept after one fix (R4-1).** R3-2, R3-3, R3-4 and R3-5 are closed. R3-1 is closed except at `Ch1`.

### R4-1 (major, one-line fix): `Ch1`'s prefix pre-charges the children's `Vec`, so `Ch1` to `Chk` is not re-establishable

`Rv64mcFaithful/ProofF/Bus/VerifyBusBalance/Cut.lean:612` (`layerParts`), `:689` (`Ch1`'s `layerSpent L pt.length 4`), `:705` (`Chk`'s 6); twin `contracts/bus_b2_cuts.py:118`.

`layerParts` is said to be in allocation order, but its third entry, `alignSize (4 * Vec.byteSize)` (the children's outer buffer), is allocated at 854, after the cut at 851, while the first `next_scalars` (`collectP`, the fourth entry) runs at 775, before it. The listing's order is: equalities 722, sumcheck 758, child 0 at 775, [cut 851], children buffer 854, children 1 and 2 at 876 (twice), products 974, `y` 1817, values and the three `multilinear_eval` transients 1857 to 1903, concat 1972.

Scenario. At `Ch1` the heap has taken parts 0, 1 and one `collectP`; the cut states `τ ≤ B + (p0 + p1 + vec + collect)` with `B = τ0 + gkrTop l - gkrP L |pt|`, which is true (it over-charges by `vec = 96`). From 851 to 937 the code allocates `vec` and two `collectP`, and the callees give only `τ' ≤ τ + D`, so the proof derives `τ_937 ≤ B + prefix 4 + vec + 2 collect = B + prefix 6 + 96`. `Chk` asks for `B + prefix 6`. The statement at `Chk` is true of the machine, but not provable from `Ch1` as stated: the same failure as R3-1, moved to one edge. The fuzz cannot see it (the twin checks `budget` against the actual top, so an over-charge always passes).

Fix: swap entries 2 and 3 of `layerParts` (first `collectP`, then the `Vec`) and give `Ch1` the prefix 3. Then `Sc` (2) to `Ch1` (3) charges one `collectP`, `Ch1` (3) to `Chk` (6) charges `vec + 2 collect`, and `layerParts_sum` still closes by `omega`. Mirror it in `layer_parts` and the `Ch1` check in the twin, and in the map's R3 paragraph.

The other edges I checked and they hold: `GInv` to `Sc` (parts 0, 1); `Chk` (6) to `Prod` (7) (products, 974); `Prod` to `Prod` and to `Prods` (no allocation); `Prods` (7) to `Ys` (8) (free at 1805, `y` at 1817); the unchecked path `Chk` (6) to `Ys` (8) over-charges the products and nothing later depends on it; `Ys` (8) to `Vals` (12) (values `Vec` and three transients, in any order since `MlCall` at 1857 and 1903 carries no heap); `Vals` (12) to `GInv` (13 parts, `layerParts_sum`, then `gkrP`'s unfolding); every cut to `ErrL`/`ErrG` (budget `vbbP`, and `prefix 6 + 96 ≤ layerP`). The two `doReserveAndHandleGlobal` calls (912, 1928) are on the grow paths of buffers of capacity 4 holding 3.

### R3-2: closed

Each word of my round-3 table is a field: `LSlots.layer` (`sp + 0x78 = L % 2`, read at 1810); `Sc` (`x16`, `sp + 0xa8`, `x23`, `x24`); `Ch1` (`x8`, `x9`, `x18`, `x19`, `x22`, `x23`); `Chk` (`x22`, `x23`, `x24`); `Prod` (`cursor`, `ProdMasks`, `acc` in `x5`, `x28`); `Ys` (`x22`); `Vals` (`x8`, `x12`, `sp + 0x1e8`, `sp + 0x1f0`). The cursor formula matches 1007 to 1011 (`x12 = ptr + 8 + 16 k`, end `ptr + 8 + 16 * 2^step`).

Independent comparison with K's `liveness.py` (`a7f708e72e`, conservative rules) at 766, 851, 1013 and 1946, against the Lean structures directly (not through the twin): every register K reports live, minus the argument registers a later call sets itself, is a field of `Sc`, `Ch1`, `Prod`, `Vals` (766: x8, x16, x18, x19, x21 to x27; 851: x8, x9, x18 to x27; 1013: x5, x8, x12, x19 to x23, x25, x28; 1946: x8, x9, x10, x12, x13, x18, x21, x24 to x27). No omission found.

Audit of `vbb_liveness.py` and its log (51 cuts, 12 not ok, all post-GKR; 0 unjustified failure-path reads):

- `arity`: taken from the map's section 7, a hand-written table. I recomputed, for every call, the argument registers written before it and compared: no row is missing; the in-scope sites where a written register is not in the row (183, 628, 974, 1972) are temporaries (1972: `ConcatVecEC`'s `Pre` reads `x10`, `x11` only, the code is specialized to two vectors). Sound here, but the tool trusts the table: a wrong row hides a register silently.
- `out-kill`, `ok-kill`: all 18 sites have `a0 = sp + c` set in the same straight-line block with no branch target and no other write of `x10` between (checked by script). `out_slots` itself does not stop at a `load x10` or at a branch target (minor, no site affected). `BusLayout` is 56, `ResultE`, `Vec`, `OptionE` 24, as `OUT` says. In the front the out-kill drops are slots first written by post-GKR callees, so the totality of `TryMapC`, `ClaimC`, `FrameworkC`, the constructors is a claim to recheck with the post-GKR cuts. `ok-kill` is justified by `err_reads`' taint walk; its forced arms at 829 and 921 (`R33`) rest on `NextScalarsC'`, a `Pending` hypothesis. `j in ERR_READS` never holds (string keys), which only makes the walk stricter.
- `unwritten`, `dead-load`: no line in the log; these rules dropped nothing.
- `call-cut`: 16 auxiliary cuts, none at a part's first label (map section 5). Three post-GKR ones (2747, 3015, 3254) are the last label of their part; out of scope, recheck next round.
- `DEAD`: `res + 8`, `res + 16` reasons are right: 187 stores `x10`; 2080, 2081 store `x16`, `x15`; at 2603 the word at `sp + 0x148` and `x9` flow only to those stores (through `sp + 0x88`), no branch reads them. `VerifyBusBalancePost` states only the tag.
- Limitation (minor): the check is "the twin reads the word", not "the field pins it"; and reads are unioned over all visits of a cut.

### R3-3: closed

`NextScalarsC'` (`Bus/Pending.lean`) is textually identical to `NextScalarsC` at `853e04f953` (diff: only the namespace's `end`). `ResultVecE.Err.f0 = 8`, `VerifierError.StreamExhausted.tag = 2`. At 829 `x10 = [sp + 0x148] = 2` and `x24 = 2^64 - 1` (`Sc.held`), at 921 `x19 = 2` and `x22 = 2^64 - 1` (`Ch1.held`), so both take the `Err` side. At 2603 no statement about `sp + 0x148` is needed: its part (2603 to 2622, then 2078) only stores it as payload, and `layerErrRest`'s `at2603` does not mention it. `ErrL.stream` at 2482 is harmless and unused by the part (payload only).

### R3-4: closed

`0 < (busLayoutRust ...).depth` is in `VerifyBusBalancePre` (`Defs.lean:272`) and the twin (`depth_pos`). `VbbPreObligation` no longer carries `|tables| = 6`; `tablesRust_length` and `buildLayoutRust_tables` are theorems with the standard axioms. Minor: the map names track E for the discharge but does not write the route (`logMemory ≤ depth` with `1 ≤ logMemory` from `buildLayoutRust`).

### R3-5: closed

`Smp 1` at 284 is in the docstring, `SMP_K` and `CUTS` (`vbb-smp-1`), reached 23 times on the fixtures and 24 constructed.

### Fuzz

`cut-cursor`: `vbb-prod` fails 84 times on `Prod: cursor`. `cut-stream`: `vbb-err-l-c` (2482) fails once on `ErrL: stream`, on `trunc-gkr-children-2`. Both mutations are caught where they should be. Not rechecked: the 9901 fixture run, and the masks' constants against the rodata.

### List

1. R4-1 (major): reorder `layerParts` (child 0's `collectP` before the children's `Vec`), `Ch1` prefix 3; twin and map likewise.
2. Minor: `out_slots` should stop at any write of `x10` and at branch targets; say in the map that `arity` trusts section 7 and that the check is of reads.
3. Minor: write `0 < depth`'s discharge route in the map.
4. For the post-GKR round: the totality of the `OUT` callees' posts; the call cuts at 2747, 3015, 3254; `from_elem<Form>` at 2741 passes no `a2`.

## Round 5 (commit `b21ea89559`, `formal/rv64mc-faithful-wb2`)

Reviewed the committed tree at `b21ea89559` (t12's head is now the merge `77848a82b1`, which does not touch `ProofF/Bus`). `lake build --no-build` reports `VerifyBusBalance.Cut` up to date. Nothing edited; one scratch Lean probe, removed.

**Verdict: accept after fixes.** Two statement gaps (R5-1, R5-2) and one tool gap that hid them (R5-3). R4-1 is closed. The budgets after the GKR, the excluded edges, the boundary cuts and BOut's over-charge are sound.

### (1) R4-1: closed

`layerParts` (`Cut.lean:630`) now lists child 0's `collectP` before the children's `Vec`; `Ch1` charges prefix 3 (`:707`), `Chk` 6. The twin's `layer_parts` and the map agree. `vbb_allocs.py`'s walk gives `766 -> 851: collect` and `851 -> 937: collect collect vec`, matching my reading of the listing.

### R5-1 (major): `LayoutsAt` is missing at `Mem`, `Fin`, `Cl`, `Bs`, `Bp`, `Chkd`, `SOut` and `OkOut`

`Cut.lean:983` (`Mem`), `:1005`, `:1030`, `:1049`, `:1077`, `:1101`, `:1299` (`SOut`), `:1313` (`OkOut`). Each of these owns `bL` in its heap but has no `layouts : LayoutsAt l (spOf R0) m bL` field; only `SInv`, `BInv`, `BOut`, `AsForm`, `Pw`, `EvCall` and `ErrCommon` have it. The three `BusLayout`s are on vbb's own frame (`sp + 0x218`, `0x250`, `0x288`), inside the write set, so `FrameW` gives nothing about them.

Scenarios, all sufficiency (the statements are true, the layouts are untouched):
- `Chkd` (2668) to `SInv 0` (2797): `SInv.layouts` is asked and no field of `Chkd` gives it.
- `OkOut` (3448) to the return: 3484, 3487, 3490 call `dropGlueBusLayout` on `sp + 0x288`, `0x250`, `0x218`; its `Pre` needs the layout at that address owning its blocks. `SOut` to `OkOut` must carry it too.
- Every `Err` path of the parts from `Mem` to `Bp` (2133, 2187, 2309, 2328, 2344, 2452 failing, then the frees through 3511, 3523, 2362, 2366, 2379) ends at `ErrG`/`ErrG2`, whose `ErrCommon.layouts` is asked.

Why the checks passed: the twin reads the layouts' words at these cuts only to compute `own` (`post_own` calls `layouts_fields` and drops its verdict, `bus_b2_cuts.py:1157`), so `vbb_liveness.py` sees the slots read; and `dropGlueBusLayout` reads them through a pointer, which the tool does not count at all (R5-3).

Fix: add `layouts : LayoutsAt l (spOf R0) m bL` to the eight cuts (or to `PostHd` and to `SOut`, `OkOut`), and the twin's `layouts` check (the first component of `layouts_fields`).

### R5-2 (major, one conjunct): `SOut` does not state the records iterator's end, which 3400 reads

`Cut.lean:1299`. After `SOut` the code writes `3` to `sp + 0x3c0` (3396) and calls `dropGlueEnumerateIntoIte` on `sp + 0x3c0` (3400). `array::IntoIter<Side, 3>` keeps `alive.start` at `sp + 0x3c0` and `alive.end` at `sp + 0x3c8` (written at 2750, 2751); the drop frees the records from start to end. `RecordsAt` states `sp + 0x3c8 = 3` at `SInv` and in the block loop, but `SOut` has no `records` field, so the drop's `Pre` (start = end, nothing to free) cannot be discharged. Fix: `m.getMem (spOf R0 + 0x3c8#64) = 3#64` in `SOut` (or `RecordsAt .. 3 []`), and in the twin.

### R5-3 (major for the tool, rule 17): `vbb_liveness.py` does not count what a callee reads through a frame pointer

`vbb_liveness.py`'s `step` gives a call only its argument registers as uses. A frame object passed as `sp + c` and read by the callee is never live for it: the layouts at 3484 to 3490, the iterator at 3400, the claims' `Vec` at 2364, the block's form at 3015 and 3254, closure 2's environment at 2698 and 2716. L's `liveness.py` (`62ba749f6a`) has this rule (`--frame`, `--arg`, `--obj`: a call reads the declared bytes through each frame-pointer argument). Together with "a twin's read counts even when its verdict is dropped", this is how R5-1 and R5-2 passed with `0 not ok`. I checked the other pointer-read objects by hand and they are stated where a cut separates the write from the call (`ClaimsAt` at `Cl`, `Bs`, `Bp`; `FormAtH` at `sp + 0x520` in `AsForm`, `Pw`, `EvCall`; the records through `RecordsAt`); the rest are built inside the calling part.

Fix: give `step` the callee's frame reads (L's `--arg`/`--obj` table, or reuse L's tool with `--frame`), and record a twin read only when it reaches a returned check.

Rule 17 otherwise, checked against the Lean directly (my script: B's refined live sets against the registers and `sp` offsets each structure names through its definitions): at all 14 cuts every live register is a field, and every live slot is named or is the second or third word of a `Vec` a structural predicate covers (`WeightsAt` 0x2c0, the point 0x2d8, `MemAt` 0x2f0, `ClaimsAt` 0x308, `BpAt` 0x350, `TotalsAt` 0x390, `FormsAt` 0x3a8, `FormAtH` 0x520), except the layouts of R5-1.

### (2) `vbb_allocs.py` and its excluded edges

The walk is sound for what it checks (multisets of parts per edge; `over` only where the path allocates a subset). Each exclusion against its conjunct:
- 785, 797, 810, 882 (word 0 against `2^64 - 2`): justified. `NextScalarsC'`'s `some` arm states `m'.getMem (regs .x10 + Vec.cap) = collectCap n` and its `none` arm `ResultVecEAt .. none []` (word 0 is `2^64 - 1`); `collectCap` is a small power of two.
- 829 to 831, 921 to 923: justified by the `none` arm's word 1 (`StreamExhausted`, 2) with `Sc.held` (`x24 = 2^64 - 1`) and `Ch1.held` (`x22`).
- 1863 to 1864, 1908 to 1932: justified by `MlCall.mle_len` only together with F4's `MultilinearEvalEC`, which is not on this branch. Owed.
- 2245 to 2246: not justified at `b21ea89559` (see (5)).
- The second grow (2274 to 2477): justified by `GrowOneSpecT`'s new capacity `max (2 cap) 4` against the length 3.
All three `NextScalarsC'` exclusions rest on a `Pending` hypothesis.

### (3) The post-GKR cuts

- Truth: the capture on 9901 and the constructed run hold every cut (147 visits of `BInv`, `AsForm`, `Pw`, `EvCall`; 3 of `SInv`, `BOut`; 1 of the others), 0 failures; `cut-asf` and `cut-evw` fail 147 times each on `AsForm: part` and `EvCall: weight`.
- Saved registers: every cut has `Fr` (`Saved`).
- `Err` exits: the post-GKR `Err` paths have no cut of their own and need none (loop-free, they end at `ErrG2`); the words their frees read are stated (`sp + 0x150`, `BpAt`, `SlotAt`, `ClaimsAt`, `MemAt`, `Kept`'s values and point), apart from R5-1. All sizes come from the capacity words the same predicates state.
- Budgets: `spentTo`'s prefixes 4, 5, 10, 11, 12, 14, 17 match the parts between the cuts. In the loops: `SInv k` (17 + k) to `BInv 0` charges the selectors and `shifted`, leaving `blocksP` and the totals' 64, which is `BInv`'s form; `BInv j` to `AsForm` charges `(blockBuildP b).1` and `blocksP = (blockBuildP b).1 + asFormP`; `AsForm` to `Pw` charges `addScaledP`, leaving `blocksP` from `j + 1`; `Pw`, `EvCall`, `BInv (j + 1)` agree; `SInv 2` to `SOut` is `spentTo 20`. `asFormP` is in allocation order.
- Owed lemmas (minor): `spentTo l bc 4 = gkrTop l` (holds up to associativity, my probe reduced it to an `omega` goal) for `GkrOut` to `Mem`, and `spentTo l bc 20 ≤ vbbP l bc` for `OkOut` to the `Post` (not stated; `simp` alone timed out on it, it needs `fcAt` unfolded against `vbbP`'s `fc1`, `fc2`). State both beside `vbbPSplit`, as `layerParts_sum` is.
- Minor: `AsForm.pre` is `∃ own τ, AddScaledPre ..`. `τ` is unused by `AddScaledPre`, but `own` is the target form's blocks, and `AddScaledPost` returns `live.diff own`; to rebuild `Pw`'s `perm` and `FormsAt` the proof must identify `own` inside `bfm`. Say so in the cut (`own` a sublist of `bfm`) or note the lemma it needs.

### (4) B's flags

- Totality of the `OUT` callees' posts: the out-kill rule needs only that the callee does not read its result slot before writing it; all the listed contracts are `ContractTH`, or `ContractXTH` whose failing return is a stop (`TryMapC`, `FrameworkC`). I read `TryMapPost` (both claims, 96 bytes), `ClaimPost` (48), `FrameworkPost` (the `Vec` and its capacity 3). A word a post left unstated would stop the caller's proof, not hide a cut omission.
- 3015 and 3254 as boundaries, 2747 auxiliary: right. Parts B33 and B35 end at the call, B34 and B36 start after it, and `AsForm` and `EvCall` carry the full loop state (`x8`, `x23`, `x25`, `x9`, `x20` and the frame). 2747 is inside B31 (2668 to 2796).
- Rule 18: the allocator invariant is its own field everywhere (`HeapAt.allocator`, `LHeap.allocator`, the four loop cuts). The map's sentence "no cut states the Model's `Fail` unreachable" is inexact: `ErrCommon.model` (`Cut.lean:842`) is `run t = none ∧ ¬ VerifyBusBalanceFail l bc t`, an `Err`-side Model fact inside every `Err` cut. It is a field of its own, like the budgets; but a field of the structure the part must establish is not deletable later without restating the cut. If rule 18 means deletable, the budget and `ErrCommon.model` want to be separate predicates over the same cut; that is a decision for the coordinator, not a defect of this commit.

### (5) `ClaimsFromPost`'s capacity

Not in `b21ea89559` or `77848a82b1`: owed. The working copy has it uncommitted (`Bus/ClaimsFrom/Defs.lean`, `m'.getMem (regs .x10 + Vec.cap) = 2#64` in `ClaimsFromPost`, and a 6-line change in `ClaimsFrom.lean`). The conjunct is the right one: `Cl`'s `ClaimsAt` (capacity 4) and prefix 10 need exactly one grow, from 2 to 4, at the first push. The map's alternative route (through `BufH` and the drift) does not give it: a drift bounds the top, not the block's size. Review the commit when it lands (the proof and a fuzz log; `run_capture_b1_claims_cap_9741.log` is untracked).

### (6) `BOut`'s over-charge on sides 1 and 2

Safe and usable. `BOut k` states `spentTo (18 + k) - 64`, derivable from `Pw` or `BInv` (`τ + blocksP .. + 64 ≤ spentTo (18 + k)`), and the subtraction does not truncate (`sideP` contains the 64). On side 0 the grow at 3391 spends the 64 and gives `SInv 1` exactly; on sides 1 and 2 the grow branch is refutable (`TotalsAt`: capacity 4 when `ts ≠ []`, and `|ts| = k < 4` from `sidesTo`), so `SInv (k + 1)` and `SOut` hold with 64 to spare. `vbbP` is an upper bound by its docstring, so the slack costs nothing.

### List

1. R5-1 (major): `layouts : LayoutsAt` in `Mem`, `Fin`, `Cl`, `Bs`, `Bp`, `Chkd`, `SOut`, `OkOut`; twin check.
2. R5-2 (major): `sp + 0x3c8 = 3` in `SOut`; twin check.
3. R5-3 (major, tool): callee reads through frame pointers in `vbb_liveness.py`; do not count reads whose verdict is dropped. Rerun.
4. Owed: `ClaimsFromPost`'s capacity (uncommitted in t12); F4's `MultilinearEvalEC`; `NextScalarsC'` (Pending).
5. Minor: the two `spentTo` lemmas; `AsForm.pre`'s `own`; the map's rule-18 sentence.

Not checked: the 9901 capture beyond the reach counts; the callee contracts still to be written (`dropGlueBusLayout`, `dropGlueEnumerateIntoIter`, `dropGlueVecColumnClaim`), whose `Pre`s R5-1 and R5-2 anticipate; L's `liveness.py` was read for its rules, not run on this template (its `--cuts` mode does not parse this file's `spOf R0 + c` spelling).

### Round 5 addendum: `45392969d4` (`ClaimsFromPost` pins the capacity)

This replaces "owed" in (5) and the 2245 to 2246 line in (2).

- Statement: `ClaimsFromPost` gains `m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = 2#64` (`Bus/ClaimsFrom/Defs.lean`), the same form as `FrameworkPost`'s and `NextScalarsC'`'s capacity conjuncts. `ClaimsFromPre`, `ClaimsFromOut` and the drift are unchanged, and the contract has no other user in `Rv64mcFaithful` yet, so nothing else moves.
- Against the code: the template's last three stores before `ret` write the pointer at `a0 + 8` and one register at `a0 + 0` and `a0 + 16`, which the proof's `fin` models as `2` at both. Capacity 2 is the header store, not an inference.
- Proof: `ClaimsFrom.run` closes the new goal from `fin` by two `getMem_setMem` rewrites; `lake build --no-build Rv64mcFaithful.ProofF.Bus.ClaimsFrom` is up to date on the committed file, and `#print axioms ClaimsFrom.total_image` gives `propext, Classical.choice, Quot.sound`.
- Fuzz: the capture on 9741 holds 23 calls with 0 failures; `b1-claims-cap` fails 3 of 3 calls on `capacity`; `fuzz_b1 claims_from` passes 847 and `cap-off` fails 126 on `capacity`.
- The excluded edge: 2245 to 2246 is now justified by this conjunct (length 2 from `ColumnClaimsAtH`, capacity 2 from the new word, so the first `push` grows, to 4 by `GrowOneSpecT`). Minor, stale text: the commit did not update what cites it. `vbb_allocs.py`'s `AFTER_WHY[2232]`, `run_vbb_allocs.log` line 39, the map's row for 2245 to 2246 (section 9, still "(open)") and its open-items line still say the capacity follows "only through `BufH` and the drift, not a conjunct of its own". Update the three and regenerate the log.

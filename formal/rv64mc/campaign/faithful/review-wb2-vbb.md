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

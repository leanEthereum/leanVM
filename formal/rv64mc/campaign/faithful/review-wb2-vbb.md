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

# Wave K1's defence (track K, Keccak GKR)

- **Worktree:** `/home/devops/leanEthereum/leanVM-t13`, branch `formal/rv64mc-faithful-wk1`.
- **Base:** `aadb65608`. It was fast-forwarded to `ade1f7dcf` (batch I's `capture.py` fixes, on the coordinator's instruction) and merged with `48a135af9` (WFcommon's `DstOk` and stop-hook rules, docs only).
- **Brief:** `waves.md` 3.5, wave K1: `KeccakShape::segments`, `Zip<Chunks, Iter>::new`, `verify_layer`'s closures 3, 4 and 5, `linear_transpose<E>`, `drop<keccak::Claim>`, `drop<Vec<(Vec<E>, Vec<E>)>>`, and the maps of `keccak::open` and `verify_layer`; following `WFcommon.md`.
- **Commits:** `c0b9373fb` (segments, `Zip::new`, `Callees.lean`, the capture hook), `7cbcc1414` (the two drops, `Shared/Repr/Keccak.lean`), `9af90d3be` (closure 4), `2a853a841` (merge of `48a135af9`), `4b2370c29` (closure 3), `68a62e5a4` (`linear_transpose`), `3b006afc0` (closure 5), the docs commit with this file, the maps and the ledger's hashes (`c9d8827e2`); after the review of K1 (round 1, section R), `8fa229a62` (R1-5) and the fix commits listed there.

The lead proved `segments` and `Zip::new` and wrote the callee module and the fuzz hook; one sub-agent per remaining function (and one for the maps) wrote its contract, fuzz and proof in this worktree, and the lead built, audited and committed each.

Every image theorem below is pinned to `[propext, Classical.choice, Quot.sound]` by `#guard_msgs in #print axioms`. `grep -rn "sorry\|admit\|native_decide\|bv_decide\|implemented_by\|^axiom"` over `Rv64mcFaithful/ProofF/Keccak/`, `Drop/DropGlueClaim*`, `Drop/DropGlueVecPairs*` and `Shared/Repr/Keccak.lean` is empty. Each module was built with `lake build <module>` through `lean-slot.sh` (rc 0, no warning from these modules; `warningAsError` is on).

## 0. Shared decisions

### K0-1. Callee contracts as verbatim copies (`Keccak/Callees.lean`)

- **What.** The owners' current statements, copied verbatim into `Rv64mc.ProofF.Keccak.Callees`, flagged for reconciliation, each with the commit that last changed it: `ClmulC`, `DotStop` (F1, `ed4b1d0c9`); `DotPost`, `DotC` (F1, `2768d7a34`, two-sided); `EListAtH`, `ESliceH` (F1, `b9be43ce5`, the review of F1: over `GenF.Layouts.E`, no alignment asked of an empty slice), all unchanged at `formal/rv64mc-faithful-wf2`; `MemsetGH` (T1, `346e62c79`, unchanged at `formal/rv64mc-faithful-wt1`). `MemcpyGH` is on the base (`BytecodeNew/Cut.lean`) and is used from there. Wave K1 first copied `ESliceH` before `b9be43ce5` (review of K1, R1-1): the eight modules that read its old shape (`SumLocal/Loop`, `Inner`, `SumLocal`, `LaneWeights/State`, `PartA`, `PartB`, `LaneWeights`, `LinearTranspose/Common`, `Entry`) are ported to F's current one, with no bridge lemma, so K's contracts are stated over the campaign's one slice predicate.
- **Why.** The owners' frozen statements are not on K1's base; the brief allows a module of our own. A named hypothesis per theorem would repeat the statement in every image theorem.
- **Claims.** Each `def` body equals the owner's current text character for character.
- **Evidence.** A script comparing the `def` blocks of `Callees.lean` with `formal/rv64mc-faithful-wf2`'s `Shared/Contracts/{Field,Multilinear}.lean` and `formal/rv64mc-faithful-wt1`'s `Mem/Defs.lean` prints `same` for all seven (`ClmulC`, `EListAtH`, `ESliceH`, `DotPost`, `DotStop`, `DotC`, `MemsetGH`). At the merge the lead replaces `Callees.X` by the owner's `X` and deletes the module; no proof changes.

### K0-2. The capture hook

- **What.** `capture.py` imports `contracts/k1.py`, which gathers every `contracts/k1_<fn>.py`'s `CONTRACTS` (one line in `capture.py`, re-applied after the fast-forward to `ade1f7dcf`).
- **Why.** Five agents added contracts in parallel without editing one file.
- **Evidence.** Only runs with the fixed `capture.py` (stops, `StackW` frames, windows, conventions) are cited below; runs made before the fix were deleted.

### K0-3. The `DstOk` rule (WFcommon 3, wave W1)

Checked for every K1 contract: `ZipNewC` and `LaneWeightsC` state `DstOk` on the slot they write, and `LinearTransposeC` and `NextWeightsC` state `Shared.VecSlotOk` (8-aligned, on the caller's stack below `0xc0000000`), `DstOk`'s stack case or stronger; `SegmentsC` and `SumLocalC` store only into their own frame (checked on the templates: every store is `sp`-relative); the drops store only into the allocator's static (in `HeapW`) and free owned blocks; `NextWeightsC`'s iterator at `a1` is loaded only (labels 15, 16, 56, 58), and its buffer is allocated by the call. No contract changed for the rule.

## 1. `KeccakShape::segments` (32 instructions), lead

- **Contract** (`Keccak/Segments.lean`): `SegmentsC env p i need := HoldsTH env p i need SegmentsPre SegmentsPost (fun regs _ a => StackW env (regs .x2) (fun _ => False) a)`, with `SegmentsPre`: `a0` 8-aligned and `inWindow a0 16`; `SegmentsPost`: `r' .x10 = BitVec.ofNat 64 (shapeAt m (regs .x10)).segments`, `shapeAt` reading `log_steps` and `depth` at `GenF.Layouts.KeccakShape`'s offsets. No stop.
- **Why.** A plain value with no failure, so two-sided by construction. rustc folded the `take_while` into comparisons of `depth` with 24, 12, 8, 6, 4, 3, 2; `segments_cases` is the Model's value by those comparisons (`interval_cases` and `decide` below 25, the first product above it). The map agent found that `verify_layer` and `open` inline their own `segments()`, which differs from the Model above `depth = 24` (see 9); this function returns the Model's 0 there.
- **Theorem.** `Keccak.Segments.total_image (env) (need) : SegmentsC env (liftProg GenF.fns) GenF.Idx.Verifier.Keccak.KeccakShape.Segments need`, no hypothesis.
- **Pre at the call sites.** `verify_keccak` passes `&shape` in its frame (capture: 12 calls, `Pre` held).
- **Evidence.** `wk1_small.py segments 3000 921`: 3000 ok over results 0, 1, 2, 3, 4, 6, 8, 12, 24; mutation (`<` for `<=`) 53 FAIL. `capture.py --contracts k1small --flips 1 --seed 941` (36 fixtures): 222 calls, 0 failures, rc 0; `--mutate k1-segments-lt`: 2 failures, rc 1.
- **Cost.** `total` 69,181 heartbeats; module 7.5 s.

## 2. `Zip<Chunks<E>, Iter<E>>::new` (28 instructions), lead

- **Contract** (`Keccak/ZipNew.lean`): `ZipNewC env p i need := HoldsTH env p i need (ZipNewPre env) ZipNewPost (fun regs m a => StackW env (regs .x2) (ZipNewOut regs m) a)`; `ZipNewPre`: slot `a0` 8-aligned and `DstOk … 56`, the `Chunks` at `a1` 8-aligned and `ReadOk … 24`, its chunk size nonzero; `ZipNewPost`: the seven words (the `Chunks`' three, `a2`, `a3`, `0`, `zipLen len chunk a2 a3 = min(len.div_ceil(chunk), (a3 - a2) / 16)`); `ZipNewOut`: the slot's doublewords. No stop.
- **Why.** The division by zero panics only for a zero chunk size and a nonempty slice; `chunks(64)` never builds one, so `Pre` excludes it (WFcommon 2's preference) and the panic branch is closed by `absurd`. Alignment is required because the emulator (and the statement's machine) fault on misaligned doubleword access: the first fuzz run with unaligned pointers faulted.
- **Theorem.** `Keccak.ZipNew.total_image (env) (need)`, no hypothesis. `chunks_size` and `zipLen_eq` carry the arithmetic.
- **Post's user.** `SumLocalC`'s `MapAt` reads the same seven words (offsets 40 and 48 hold `0` and `zipLen`).
- **Evidence.** `wk1_small.py zip_new 3000 921`: 3000 ok, slot in heap or stack, `Chunks` in heap, input, static data or stack; mutation (no rounding up) 145 FAIL. Capture (same run as 1): 210 calls, 0 failures; `--mutate k1-zip-index`: 24 failures, rc 1. (A first mutation, `k1-zip-floor`, was not caught on the fixtures, whose slices are multiples of 64; it was replaced.)
- **Cost.** `total` 117,747 heartbeats; module 10 s.

## 3. `drop<keccak::Claim>` (45) and `drop<Vec<(Vec<E>, Vec<E>)>>` (68), sub-agent

- **Representation** (`Shared/Repr/Keccak.lean`, K's per `waves.md` 2.2): `KeccakClaimAtH M a c bs` (`value` by `EAtH`, `mu`, `point`, `weights` by `EVecAtH` at `GenF.Layouts.KeccakClaim`'s offsets, `bs = bm ++ bp ++ bw`); `EPairAtH`, `EVecPairsAtH := VecAtH VecEVecE.byteSize EPairAtH` (for `walk`, E).
- **Contracts** (`Drop/DropGlueClaimDefs.lean`, `Drop/DropGlueVecPairsDefs.lean`): `ClaimDropT env p i need := ∀ c bs live own τ, HoldsTH env p i need (fun regs m => ClaimDropPre c bs live own τ regs m ∧ HeapPre env.alloc live own τ m) (fun _ _ _ m' => HeapPost env.alloc live own τ 0 (DropPost live bs) m') (HeapW env live own fun _ _ _ => False)`, with `ClaimDropPre`: `KeccakClaimAtH m a0 c bs`, `HdrAtN live bs sp a0 88` (8-aligned, on the caller's stack or inside a live block not in `bs`), `bs.Nodup`, `bs ⊆ own`; `ClaimDropC` its `ContractTH` form at `P = D = 0` (`ClaimDropT.toC`). `VecPairsDropT`/`VecPairsDropC` likewise over `EVecPairsAtH` and 24 bytes. `DropPost live B live' := live' = live.diff B ∧ ∀ b ∈ B, b ∉ live'` (P1's).
- **Why no stop.** `deallocate`'s panics need a block not in use; every freed block is in `bs ⊆ own ⊆ live` (`free_contract`), so the stop-free form is exact and stronger than `HeapStop`.
- **Why `bs` in the representation's order.** `live.diff bs` is invariant under permutation (`List.Perm.diff_left`), so the drop takes exactly what the producer (`verify_layer`, `walk`) states; the pairs' buffer is listed first though freed last.
- **Theorems.** `Drop.Claim.total_image`, `contract_image`, `Drop.VecPairs.total_image`, `contract_image`, for every `need` at least `GenF.Needs` (112, 144), from `hae` only; `deallocate` by `Alloc.Deallocate.total_image`.
- **Reuse.** `HS`, `hs_next`, `free_step`, `free_contract`, `hs_post`, `allocAt_above` and more imported from `Drop/DropGlueVecVecForm/`; new frame-generic `site_gen`, `hdr_keptN`.
- **Evidence.** `capture.py --contracts k1drops --flips 1 --seed 902` (36 fixtures): 47 calls (26 claim at `verify_keccak`, 21 pairs at `walk`), 0 failures, rc 0; `--mutate drops-own-short --seed 903`: 18 failures, rc 1. `wk1_drops.py claim 3000 911`, `pairs 3000 912` (llff heaps, headers on the stack or in unowned blocks, capacities zero): 3000 ok each, checking the hole list and `used` after the frees, `HeapW` writes, window reads, no halt; mutations 99 and 85 FAIL.
- **Cost.** `Claim.total` 106,889 heartbeats, `VecPairs.total` 149,173, the rest under 15,000; modules 9.1 s, 8.0 s.
- **Look hard at.** `HdrAtN`'s heap case when `own` holds the box the header lives in (`hdr_keptN`'s use of `live.diff bs`); the pairs loop's `St` never mentioning `x18`, set only on the `len ≠ 0` path.

## 4. `try_from_fn` with closure 4 (228), sub-agent

- **Contract** (`Keccak/LaneWeights/Defs.lean`): `LaneWeightsC env p i need := ∀ eqLane beta, HoldsTH env p i need (LaneWeightsPre env eqLane beta) (LaneWeightsPost eqLane beta) (fun regs m a => StackW env (regs .x2) (LaneWeightsOut regs m) a)`; `Pre`: slot 8-aligned and `DstOk … 400`, `ESliceH env sp a1 a2 eqLane m`, `25 ≤ eqLane.length`, `a3`, `a4` the limbs of `beta`; `Post`: `EListAt m' a0 ((laneWeights eqLane beta).map Model.limbs)` (legacy `Spec.Keccak.LaneWeights.laneWeights`, which `nextWeightsRust_eq` ties to the Model); `Out` the 400 bytes. No stop.
- **Why.** The only panic is a slice shorter than 25; `verify_layer` passes `eq_kernel` of 5 coordinates (32 elements), so `Pre` excludes it. Rejected: an `Option` model with the exact stop.
- **Parts.** `partA` (head to label 53), `partB` (53 to 124, three `clmul`), `partC` (124 to the head or 191, three `clmul`), `tail`, composed by `Total.loop`. The `% 5` by multiply-high with `⌈2^64/5⌉` is checked for all 25 lanes by kernel `decide`.
- **Theorem.** `Keccak.LaneWeights.total_image (env) (hC : ClmulC … GenF.Needs.Verifier.Field.Clmul) (hM : MemcpyGH … GenF.Needs.Memcpy) (hd : DivFiveData env) (hn : GenF.Needs.Core.Array.TryFromFnNeverShortCircuHc949fc7d ≤ need)`; `DivFiveData env` (`Keccak/Data.lean`) is the word `(0xa0000338, 0x3333333333333334) ∈ env.data`, stated once for track K (R1-4).
- **Evidence.** Capture `--seed 1411`: 200 calls at one site (`verify_layer`, `0x80022018`), 0 failures, rc 0; mutation `k1lw-swap`: 24 of 24. `wk1_laneweights.py 3000 1402`: 2710 in contract, 290 short slices halting with `a0 = 2`, 0 FAIL; mutation 86 FAIL.
- **Executor note for K2.** `rawStack`/`ownStack` match `Env.stackLimit`, not `EnvH`'s, so a non-stack read after a stack store needs explicit `Ne` hints (`n1` to `n12` in `PartB`).
- **Look hard at.** `St.call`, `St.push`; `ESliceH`'s reassembly in `total`; the tail's frame through `DstOk`.

## 5. `E::sum` with closure 3 (136), sub-agent

- **Contract** (`Keccak/SumLocal/Defs.lean`): `SumLocalC env p i need := ∀ ws zs ls, HoldsTH env p i need (fun regs m => MapAt env (regs .x2) (regs .x10) ws zs ls m) (SumLocalPost ws zs ls) (fun regs _ a => StackW env (regs .x2) (fun _ => False) a) (SumLocalStop ws zs ls)`; `MapAt`: the 64-byte `Map` (the `Zip` as `ZipNewPost` writes it with chunk size 64, then `&eq_z`'s header pointer at 56) readable, with `ESliceH` for the weights, `eq_lane` and `eq_z`; `SumLocalPost`: `∃ v, Model.atLocalRust ws zs ls = some v ∧ a0, a1 = v's limbs`; `SumLocalStop`: `a0 = 2 ∧ Model.atLocalRust ws zs ls = none`.
- **Why the exact stop.** `Fail` is exactly the Model's `none` (`dot`'s `assert_eq!` on a chunk of another length), and nothing is asked of the caller's lengths. The template stores only to its own frame, so `W` has no `Out` and the `Map` needs only reading (the `DstOk` rule needs nothing more).
- **Parts.** `head` (228 to 86), `inner` (86 to `dot`'s return at 100), `prod` (three `clmul`, to 228 or the return), `loop` by `Total.loop`; the field identity is `step_eq` over plain variables. A single run from 86 used about 1.59M heartbeats, hence the cut at 100.
- **Theorem.** `Keccak.SumLocal.total_image (env) (hn) (hD : DotC …) (hC : ClmulC …)`.
- **Evidence.** Capture `--seed 933` (stop hook `stop_fail`): 195 calls, 0 failures, rc 0; mutation `sumlocal-swap`: 48 of 48. `wk1_sumlocal.py 2000 941` (rerun after R1-1, empty slices at any pointer): 892 exact stops, 1108 returns (0 to 3+ pairs), 0 FAIL; mutation 29 FAIL. Capture reaches one shape (1600, 64, 32); the unit fuzzer covers empty zips, partial chunks and other `|eq_z|`.
- **Look hard at.** `step_eq`'s right side (transcribed from the executor's goal, closed by `exact`); `atLocal_none` mapping `dot`'s stop on pair `j` to the sum's `none`.

## 6. `from_iter` with closure 5 (181), sub-agent

- **Contract** (`Keccak/NextWeights/Defs.lean`): `NextWeightsC env p i need := ∀ ws zs zbs s e, ContractTH env p i need (NwPre ws zs zbs s e) (NwPost ws zs s e) NwOut (fun _ _ => nwP s e) (fun _ _ => nwP s e)`; `NwPre`: `own = []`, the slot `Shared.VecSlotOk` (8-aligned on the caller's stack), the iterator (32 bytes), the 25 lane weights (`EListAt`) and `eq_z`'s header (`EVecAtH`, its blocks live, `64 ≤ |zs|`) each `StableAt` (`Drop.Claim.HdrAtN live []`: caller's stack or inside a live block), `s < 2^64`, `e ≤ 1600`; `NwPost`: `∃ bs, live' = bs ++ live ∧ (∀ b ∈ bs, b ∉ live) ∧ EVecAtH m' a0 ((products ws zs s e).map Model.limbs) bs` (legacy `products`; `products_eq` gives `Model.nextWeightsRust` at `0..1600`); `nwP s e := if s < e then alignSize (16 (e - s)) else 0`, `nwP_le : e ≤ 1600 → nwP s e ≤ 25600`.
- **Why.** The three panics (lane index 25, `eq_z` index, capacity overflow) are excluded by `Pre`, which `verify_layer` establishes (`0..1600`, a 64-element `eq_kernel`), so the only stop is `HeapStop` at `nwP` (the allocation's `Err`). `StableAt` rather than `ReadOk`: a region read must survive the allocation and the stores (`stable_not_wr`, `fresh_apart`).
- **Parts.** `alloc_entry` (the inlined allocation), `loop` (64 to 141, `Total.loop`; the product's limbs named by `total_upd` at 134 against `maxRecDepth`), `exit` (148 to 168), `mid`, `total` (the prologue to the allocator's return, and the empty range) and `after_alloc` (from the allocator's return: `Err` and `Ok`, the hand-off to `mid`), cut at label 40 (R1-5).
- **Theorem.** `Keccak.NextWeights.total_image (env) (hae) (hC : ClmulC … GenF.Needs.Verifier.Field.Clmul) (hn : GenF.Needs.…FromIter ≤ need)`; `allocate_first_fit` and `halt` by their image theorems.
- **Evidence.** Capture `--seed 1103` (`stop_exact` with `Fail = False`): 213 calls, 0 failures, rc 0; mutation `nw-post-swap`: 48 of 48. `wk1_nextweights.py 2000 1102`: 158 no-room stops, returns with empty, partial and full ranges, arguments on the stack or in a heap block, 0 FAIL; mutation 68 FAIL.
- **Look hard at.** `alloc_entry`'s `hkeepS`; `step_core`'s frame through two stores into the fresh block; `NwPost`'s `bs` empty for an empty range.

## 7. `linear_transpose<E>` (203), sub-agent

- **Contract** (`Keccak/LinearTranspose/Defs.lean`): `LinearTransposeC env p i need := ∀ ws, ContractXTH env p i need (LtPre env ws) (LtPost ws) LtOut (fun _ _ => ltP) (fun _ _ => ltP) fun _ _ _ _ _ => Model.linearTransposeRust ws = none`; `LtPre`: `own = []`, `ESliceH env sp a1 a2 ws m`, `Shared.VecSlotOk` (slot 8-aligned on the caller's stack); `LtPost`: `∃ v bs, Model.linearTransposeRust ws = some v ∧ EVecAtH m' a0 (v.map Model.limbs) bs ∧ live' = bs ++ live ∧ ∀ b ∈ bs, b ∉ live`; `ltP := alignSize (16 * 1600) = 25600`.
- **Why the exact stop.** `assert_eq!(w.len(), BITS)` is cheap to prove and the stop is then exactly `a0 = 2 ∧ (¬ Room ∨ |ws| ≠ 1600)` with `Fail` the Model's `none`; rejected, a length `Pre`.
- **Parts.** `entry`, the `g` fill (`outer`, `inner`, `fill` by induction), the column `memset` (`cols_entry`), the column loop (`cstep`, `cols`), `alloc`, the result loop (`rstep`, `rloop`); the legacy Env-free fold lemmas (`gF`, `colsF`, `outE`, ...) imported from `Proof.Keccak.LinearTranspose` (same frame layout). Offsets are notations so the closers see literals; constants near `2^64` go through `toNat_off rfl`.
- **Theorem.** `Keccak.LinearTranspose.total_image (env) (hae) (hD : LtData env) (hms : MemsetGH … 0) (haf : AbortsH … AssertFailedUsizeUsize 0) (hn)`. `LtData`: the PI and RHO tables' words in `env.data` (`DataWords`, a flagged copy of T1's) and `DivFiveData` (R1-4; `LtData.at` gives `LtDataAt` at the image's link). The `AbortsH` is T1's proved stub, not on this base: a hypothesis beyond the brief's `MemsetGH`, closed at the merge. The bounds check's panic is unreachable under `LtData` (`64 PI[lane] < 1600`): `outer` stops at its label and closes it by `exfalso`, with no stub hypothesis (R1-2).
- **Evidence.** Capture `--seed 9321` (`stop_exact`): 213 calls (one site, slot on the caller's stack, `w` a heap block of 1600), 0 failures, rc 0; mutation `lt-post-col`: 144 of 144. `wk1_lineartranspose.py 2400 9301` (rerun after R1-1, an empty `w` at any pointer): 1485 returns (`w` in heap, input, static data), 321 length stops, 594 no-room stops, 0 FAIL; mutation 64 FAIL.
- **Look hard at.** `LtData`/`LtAddr`; `KH`'s frame after the allocation; `rstep` (933,288 heartbeats, the largest declaration of the wave).

## 8. The maps (`maps/keccak-open.md`, `maps/verify-layer.md`), sub-agent

- **What.** `maps/keccak-open.md`: 19 parts (plan: 16), largest O-E2 (labels 540 to 682, 143 instructions, no call); 14 call sites, at most 5 a part. `maps/verify-layer.md`: 19 parts plus 14 diamond lemmas and 3 small loop inductions (plan: 15), largest V-X (857 to 1092, 236 instructions, no call; cut at 998 if one run is too costly); 66 call sites, at most 7 a part; K1's contracts at 1345 (`Zip::new`), 1350 (closure 3), 1602 (closure 4), 1612 (closure 5), 1642 (`linear_transpose`).
- **Where `waves.md` 3.5 is wrong** (for K2's briefs):
  1. `instance_weights` is inlined in `verify_layer` (labels 575 to 1184, about 610 instructions), not in `open`; `open` inlines two `E` products (`clmul` inlined).
  2. Both inline their own `segments()`, which gives 5 and 1 for any `depth > 12` where the Model gives 0 above 24 (rustc relies on `verify_keccak` indexing `[segments() - 1]` first). Their contracts need `depth ≤ 24`; `KeccakShape::segments` itself (section 1) does not.
  3. `verify_layer` unrolls 14 mask tests into branches on a symbolic value (labels 74 to 233): one lemma per diamond.
- **Pre for no panic on announced data.** `verify_layer`: `|mu| = 16`, `64 ≤ |weights|`, `step < depth ≤ 24`, `4 ≤ log_steps ≤ |point| + 4`, `|point| < 2^59`; `open`: `depth ≤ 24`, `first + count ≤ segments`, `|point| - packBits = log2_ceil segments`, `|weights| ≤ 1600`. Heap shape `alloc` for both, confirmed.
- **Not done.** No cut predicate was checked with `capture.py --cut` (its `CUTS` dict is the lead's); the frame-slot tables were read off the listing and are to be confirmed per part.

## R. The review of K1, round 1 (`review-wk1.md`): fixes on `formal/rv64mc-faithful-wk1`

- **R1-1 (major), the stale `ESliceH`.** `Callees.lean` now holds the owners' current texts with the right commits (K0-1); the nine modules that read the old shape are ported, no bridge lemma. The Python slice checks (`k1_laneweights.py`, `k1_sumlocal.py`, `k1_lineartranspose.py`) follow F's form (an empty slice asks nothing of its pointer), and the unit fuzzers of closure 3 and `linear_transpose` now give an empty slice any pointer. Reruns with the fixed `capture.py`, all 36 fixture files with one flip: `--contracts k1sumlocal --seed 933` 195 calls, 0 failures, rc 0; `k1laneweights --seed 1411` 200 calls, 0 failures, rc 0; `k1lineartranspose --seed 9321` 213 calls, 0 failures, rc 0. Unit reruns: sections 4, 5, 7 (`wk1_laneweights.py 3000 1402`: 2710 in contract, 290 short slices halting, 0 FAIL; mutation 86 FAIL).
- **R1-2.** `LinearTranspose.total_image` no longer takes `panic_bounds_check`'s `AbortsH` (section 7).
- **R1-3.** Helpers reused rather than copied, and the rest listed for the consolidation pass (below).
- **R1-4.** `DivFiveData` (`Keccak/Data.lean`) states the divide-by-5 word once, for `LaneWeights` and `LtData`; `GenF.Needs.*` in `LaneWeights`' and `NextWeights`' image theorems.
- **R1-5.** `NextWeights.total` cut at label 40 (`8fa229a62`, cherry-picked from wave K2's `09f402297`): `total` 211,495 heartbeats, `after_alloc` 552,022 (table below).
- **R1-6.** The eight K1 rows of `status.md` have 13 columns; `wk1_small.py` and `wk1_sumlocal.py` lines at most 120 characters.
- **R1-8.** `--contracts k1nextweights --mutate nw-bufs-none --seed 1105` (4 fixtures): 48 calls, 48 failures, rc 1 (provenance: the returned block not named). New `nw-P-low` (the peak one doubleword short of the buffer's `alignSize`), `--seed 1106`: 48 calls, 4 failures, rc 1 (the peak bound; it fires where the allocation's top reaches the stated bound, at the calls whose `alignSize` slack is under 16 bytes).
- **R1-7** (for K2 and K3) is wave K2's: `verify_keccak`'s `0 < depth ≤ 24` (or `depth = 12`, from `walk`'s `keccak_shape`) and `verify_layer`'s result slot on the caller's stack.

## After the base merge (`formal/rv64mc-faithful-wk2-int`)

The faithful base `f05762829` (waves T1 and F1 merged) holds the owners' statements and proofs that K1 had copied or taken as hypotheses. On `formal/rv64mc-faithful-wk2-int` every copy is replaced by an import and every proved callee is applied; no K contract's statement changed.

- **Copies deleted.**
  - `Keccak/Callees.lean`: `ClmulC`, `EListAtH`, `ESliceH`, `DotPost`, `DotStop`, `DotC` now come from F's `Shared/Contracts/{Field,Multilinear}.lean`, and `MemsetGH` from T's `Shared/Contracts/Mem.lean`.
  - `Keccak/LaneWeights/Blocks.lean`: `reduce64`, `reduce_eq_reduce64`, `hi128_clmul_shr63`, `shr_shr_zero`, `eMul_eq_halves`, `eMul_eq_halves'`, `field_norm`, `getMem_data`, `total_upd`, `keepAbove`, `stackW_mono`, `stackW_sub` now come from `Shared/Lemmas/{FieldBlocks,Exec}.lean` (textually identical); `frameW_of` had no user.
  - `LinearTranspose/Defs.lean`'s `DataWords`: T's, from `Shared/Contracts/Hash.lean`.
  - `Shared/Repr/Keccak.lean`'s `PVecAtH.blocks`, which clashed with the base's: `Drop/DropGlueClaim.lean`'s `vec_site` now reads the header with the base's `VecAtH.header` and the buffer with its `PVecAtH.blocks`.
  - `Pending.lean`'s verbatim `EMulC` and `PolyEvalC`: re-exported from F's `Shared/Contracts`, with `EListAtH` and `ESliceH`.
  - `ReadOk`, `DstOk`, `MemcpyGH` are opened from `Rv64mc.ProofF.Shared` (T's `Shared/Contracts/Mem.lean`) rather than through `BytecodeNew.Cut`'s re-export.
  - Kept: `NextWeights/State.lean`'s `cnt_toNat` (restated from the legacy `FromIterET`, not on the base), and the `BytecodeNew` helpers K1 already imported (`getMem_setMem_off`, `ofNat_le`, `ofNat_lt`, `ofNat_succ`, `toNat_ofNat_lt`).
- **Hypotheses that became imports**, per image theorem. A new environment fact, `Keccak/Data.lean`'s `ClassMaskData` (`clmul`'s class mask `0x8888888888888888` at `0xa0000348` in `env.data`, the hypothesis of F's `Field.Clmul.total_image`), stated once like `DivFiveData`:
  - `LaneWeights.total_image`: `ClmulC` by `Field.Clmul.total_image`, `MemcpyGH` by `Mem.Closure.memcpy_image`; now `ClassMaskData`, `DivFiveData`.
  - `SumLocal.total_image`: `DotC` by `Multilinear.Dot.total_image` (with `Runtime.Panics.assertFailedUsizeUsize_image`), `ClmulC` by `Field.Clmul.total_image`; now `ClassMaskData`.
  - `NextWeights.total_image`: `ClmulC` by `Field.Clmul.total_image`; now `hae`, `ClassMaskData`.
  - `LinearTranspose.total_image`: `MemsetGH` by `Mem.Memset.memset_image`, `AbortsH` (`assert_failed`) by `Runtime.Panics.assertFailedUsizeUsize_image`; now `hae`, `LtData`.
  - `Segments`, `ZipNew`, the two drops: unchanged (none, none, `hae`).
- **State.** Every K1 function is `closed` in `status.md`: its image theorem takes environment facts only.
- **Evidence.** `lake build` of `Keccak.Segments`, `Keccak.ZipNew`, `Drop.DropGlueClaimImage`, `Drop.DropGlueVecPairsImage`, `Keccak.LaneWeightsImage`, `Keccak.SumLocalImage`, `Keccak.NextWeightsImage`, `Keccak.LinearTransposeImage`, `Keccak.Pending`, `Keccak.Open.Parts`, `Keccak.VerifyLayer.Parts`: rc 0, 5,930 jobs, no warning from K's modules, every `#guard_msgs` axiom pin passing.

## Helpers put where others can find them

- `Keccak/LaneWeights/Blocks.lean`: a flagged verbatim copy of F1's `Shared/Lemmas/FieldBlocks.lean` and `Exec.lean` helpers (not on the base) and `eMul_eq_halves'`; SumLocal and NextWeights import it rather than keep copies. At the merge: replace by F1's modules.
- `Drop/DropGlueClaim.lean`'s `site_gen` (a drop site's free for any frame size) and `hdr_keptN` (the header kept, any size): proposed for `ProofF/Shared/Lemmas/Drop.lean` (L's and W's drops).
- Reused rather than copied (R1-3): `BytecodeNew.Front.getMem_setMem_off` (in `ZipNew` and `LinearTranspose/Entry`), `BytecodeNew.Members.ofNat_le`, `ofNat_lt` (`RunCount.lean`) and `ofNat_succ` (`RunOrder.lean`) in `LaneWeights`, `BytecodeNew.Front.toNat_ofNat_lt` in the drops; `NextWeights.StableAt` is `Drop.Claim.HdrAtN live []`; one slot predicate, `Shared.VecSlotOk` (`Shared/Repr/Keccak.lean`), for `NextWeightsC` and `LinearTransposeC`.
- For the consolidation pass, what K would share: `getMem_setMem_off` (now in `BytecodeNew/Front/Pro.lean` and `RingSwitch/Help.lean`) and `ZipNew.getMem_off_base`; `Drop.Claim.shl4` and `NextWeights.shl4` (`n <<< 4` as `16 n`, stated differently), `SumLocal.len_lt` and `LaneWeights.len_lt` (a slice's length bound, stated differently); `LaneWeights/Blocks.lean` (F1's helpers); `DataWords` (T1's); `cnt_toNat` (the legacy `FromIterET`'s); `site_gen`, `hdr_keptN` (any drop); `HdrAtN` itself (a header on the caller's stack or in a live block).

## Heartbeat raises

| declaration | measured | limit | reason (in the file) |
| --- | --- | --- | --- |
| `LaneWeights.partB` | 343,605 | 520,000 | one executor run, 53 to 124, three `clmul` calls |
| `LaneWeights.partC` | 267,348 | 410,000 | one executor run, 124 to the head or 191 |
| `SumLocal.total` | 433,780 | 650,000 | the prologue's run, the loop's entry closed |
| `NextWeights.loop` | 250,215 | 380,000 | one executor run over the loop body, three `clmul` calls |
| `NextWeights.total` | 211,495 | 320,000 | the prologue to the allocator's return, and the empty range (cut at label 40, R1-5; was 916,167 under 1,400,000) |
| `NextWeights.after_alloc` | 552,022 | 830,000 | from the allocator's return: `Err` and `Ok`, the hand-off to `mid` |
| `LinearTranspose.rstep` | 933,288 | 1,400,000 | one executor run over both rows' paths to the next head and the exit |

Every declaration is under 1M heartbeats. Measured with `#count_heartbeats in` under `set_option Elab.async false` in scratch copies.

## Not done

- Nothing of the wave's eight functions or two maps. Every function is `closed` or `image` in `status.md`.
- The open hypotheses at the image are cross-track callees not on the base: `ClmulC`, `DotC`, `MemsetGH` (copies in `Callees.lean`), `MemcpyGH` (frozen, on the base), the `AbortsH` of `assert_failed` (T1's), and environment facts (`hae`, `LtData`, `DivFiveData`).
- The maps' cut predicates are not checked by `capture.py --cut`.
- Not deduplicated across tracks: `LaneWeights/Blocks.lean` (F1's helpers), `DataWords` (T1's), `cnt_toNat` (restated from the legacy `FromIterET`).

## Where to look hardest

- `Callees.lean` against the owners' statements at the merge (K0-1).
- `ZipNewPre`'s alignment and nonzero chunk size: `verify_layer`'s call site (map, instruction 1345) must establish them from `chunks(64)` on the claim's weights.
- `SumLocalC`'s `MapAt` is the `Zip` exactly as `ZipNewPost` leaves it plus `&eq_z` at offset 56: K2 composes the two at instructions 1345 and 1350.
- The map's finding that `verify_layer` and `open` need `depth ≤ 24` and `mu.length = 16` in their `Pre` (section 8): K2's contracts must state them.
- `LinearTransposeC`'s extra `AbortsH` hypothesis and `LtData`, `DivFiveData`: environment facts the closure must discharge from the image's static data.
- `LinearTranspose.rstep` close to 1M heartbeats (933,288).

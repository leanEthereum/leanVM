# Defence: wave 8, track P3 (field sums), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t6`, branch `formal/rv64mc-partial-p3`. Base `bff4ac1c6` (track P0's head). Head `6b88347fc`. Commits (mine):

* `4c6092703` `Bytecode::evaluate`'s inner `E::sum` (26): `Proof/Field/ESumU16W.lean`, `Table/FieldP8P3.lean`
* `84c1ba286` `verify_layer`'s iota sum (31) and `instance_weights`' bit sum (30): `ESumFilterW`, `ESumRcBitsW`, `ESumEmbedBitsW`
* `3060a87f0` `verify_layer`'s RMFE_PROJECT sum (29): `ESumProjectW`
* `e9708cdee` the ones padding's chained sum (34): `SumChainW`
* `ad66667e8` `novel_eval`'s sum (18): `ESumNovelW`
* `1ed5b90cc` `verify_layer`'s projected sum (32): `ESumRangeW`
* `63d320988` merge of track P4's `f0d7f058b` (at the coordinator's request; conflicts in `README.md` and `notes/status.md` resolved by keeping both sides: P4's text inserted, P0/P3 rows kept; row 98 is P4's, row 101 is P0's)
* `6b88347fc` style: lines within 120 columns

Paths below are relative to `formal/rv64mc/`.

## Claims common to the batch

* Only new Lean files: every Lean file my commits touch is added by them (`git show --name-status` of the seven commits lists `A` for each Lean file, `M` only for `README.md`, `notes/status.md` and my own new files). No trusted statement, existing spec or proof changed.
* No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, `maxHeartbeats` (grep over the nine files: empty). No line over 120 characters (counted in characters), no en- or em-dashes.
* Every `Table` theorem (`Table/FieldP8P3.lean`, 14 theorems: seven functions, `F` and `W` each) has `#guard_msgs in #print axioms` pinning `[propext, Classical.choice, Quot.sound]`.
* Evidence, after the last edit, from `formal/rv64mc`: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Field.ESumFilterW Rv64mc.Proof.Field.ESumU16W Rv64mc.Proof.Field.ESumRcBitsW Rv64mc.Proof.Field.ESumEmbedBitsW Rv64mc.Proof.Field.ESumProjectW Rv64mc.Proof.Field.SumChainW Rv64mc.Proof.Field.ESumNovelW Rv64mc.Proof.Field.ESumRangeW Rv64mc.Table.FieldP8P3` gives `Build completed successfully (5160 jobs).`; the only warnings are the pre-existing module-system ones (`Proof/Field/Reverse.lean`, `ESumBlockT.lean`). P4's merged modules were not rebuilt by me (under review on their own branch; they only add files).

## The one decision: functional total contracts, then `holds_abort_code`

* **What**: for each function, a total contract whose postcondition is the sum (`SumFnT := ∀ ghosts, HoldsT env p i need PreF PostF (Stop := AbortStop)`, or the default stop for 18 and 34), proved by re-running the existing total proof (`…T.lean`: same `rv_autoT`/`rv_symT` skeleton, same `Total.loop` measure) with the accumulator added to the loop invariant. The windowed partial contract is `specW := ∀ ghosts, HoldsW env p i need PreF PostF (fun _ _ _ => False)`, obtained by `ofT := (h …).holds_abort_code` (P0's recipe step 2), or `holds_stop_code` with a vacuous stop for the never-aborting 18 and 34.
* **Why**: these are class D (no partial spec) except 30. The total proofs already carry every window, alignment and footprint fact, so adding the value costs only the accumulator; a separate partial proof would redo the memory reasoning. The functional total contract (`…F` in the Table) is also what a caller's total-style functional proof will call (32 already calls 29's this way).
* **Claims**: `PreF` is always `…T.SumPreT ∧` value facts; `Out` is `False` (no writes, as the safety contracts); `PostF` states both result limbs.

## Per function

Each `PreF` adds to the safety precondition exactly what the value needs. The model terms are in limbs (`Model.eSum`, `Model.eAdd`, `Model.eMul`, `Model.eMulK`, `Model.limbs`), the callers' mirrors' inline computations (scope report section 3, "Missing pieces"). Sites from `python3 campaign/scripts/sites2.py <linkName>`: every closure sum has exactly one call site.

### 26 `Bytecode::evaluate` inner sum (`ESumU16W`)

* `PreF env us lw`: `ESumU16T.SumPreT`; `Spec.Walk.HalvesAt m ptr us`; end `= ptr + 2 * us.length`; weights `EListAt m wptr lw`, length word `= lw.length`. `PostF`: `Model.eSum (us.map (lw.getD ·.toNat eZero))`.
* Site: `SumMapIterTKVecU16EEvaluH09540813` (24) step 29, the iterator in 24's frame. `SumPreT` is what 24's total proof discharges today. `HalvesAt` and the end come from `Walk.MemberAt` (a `LiveVecAt env 2 HalvesAt` of the member's positions, `Spec/Walk/Repr.lean`); `EListAt` of the weights from `eq_kernel`'s result. User: 24 (not done), whose mirror is `Model.blockValueRust`'s inner `(pos.map fun i ↦ lowWeights.getD i.toNat 0).foldl (· + ·) 0` (equal through `eSum_eq`, `foldl_add_eq_add_sum`).
* `getHalfword_eq`: a 2-aligned halfword load is its two bytes in `HalvesAt`'s order (`b(a+1) ++ b(a)`).

### 31 iota sum (`ESumRcBitsW`), 30 bit sum (`ESumEmbedBitsW`), shared `ESumFilterW`

* `ESumFilterW.fsum f g lo z := Model.eSum (((List.range' lo (z - lo)).filter f).map g)`, with `fsum_succ_pos/neg`, `bit64_and` (the code's `x >> (z & 63) & 1`, for `z < 64`), `bit32_and` (the `u32` test: zero-extend, shift by `z & 31`, sign-extend, low bit, for `z < 32`).
* 31: `PreF env c lo hi ws`: `SumPreT`, the constant `c`, range words `lo`, `hi`, `lo ≤ hi ≤ 64`, claim weights `EListAt`, length word. `PostF`: `fsum (bit64 c) (ws.getD · eZero) lo hi`. Site `VerifyLayer` 117 (`lo = 0`, `hi = 64`, the round constant, `claim.weights`): `hi ≤ 64` holds; user `iotaRust`'s `sumRust (((range 64).filter (bit64 constant)).map (weights.getD · 0))`.
* 30: **the existing class-C spec, windowed**. `ESumBits.spec` itself cannot be proved through the total route: its `Pre` has no window and no alignment of `e`'s pointer. `specW` is `HoldsW (ESumEmbedBitsT.SumPreT ∧ ESumBits.Pre) ESumBits.Post`, a second contract beside it; `sumBits_limbs` relates `ESumBits.sumBits` (E-level `sumRust`) to `fsum`. Site `InstanceWeights` 106 (`lo = 0`, `hi = EMBED_BITS`): `ESumBits.Pre` asks `hi ≤ 24`, as stated before; `SumPreT` is what `instance_weights`' total proof discharges.

### 29 RMFE_PROJECT sum (`ESumProjectW`)

* `PreF env c lo hi ws`: `SumPreT`, captured `c = ofNat c` with `c < 64`, range `lo ≤ hi ≤ 16`, `mu` `EListAt` and length word. `PostF`: `fsum (fun i ↦ bit64 (rmfeProjectRust.getD i 0) c) (ws.getD · eZero) lo hi`. `tbl_val`: the table's words are `Model.rmfeProjectRust` (`d_c128_bf6fc22b_words = rmfeProjectRust` by `rfl`), read through `DataRef.InData`.
* **Narrowing, on purpose**: `hi ≤ 16` makes the table-index panic unreachable (the code's bound is `max(start, 16)`), so the loop's bound is fixed at `16#64`. Site: 32's frame iterator `[&c, 0, 16, &claim]`: `hi = 16`, `c` the outer index `< 47`. User: `projectedRust`'s inner sum, and 32 (done, below).

### 34 chained sum (`SumChainW`)

* `ItAt m tag q e es`: `None` (`tag = 0`) with `es = []`, or `EListAt m q es` and `e = q + 16 |es|`. `PreF xs ys`: `SumChainT.SumPreT` and both `ItAt`s. `PostF`: `Model.eSum (xs ++ ys)`. Site `VerifyBusBalance` 811 (both `Some`, the `into_iter`s of the selectors' vectors): the `EListAt`s are the vectors' elements. User: `onesPadding := (frameworkSelectors ++ tableSelectors).foldl (· + ·) 0 + 1` (`Model/Bus.lean:356`).

### 18 `novel_eval`'s sum (`ESumNovelW`)

* `PreF env cs ks`: `ESumNovelT.SumPreT`; `EListAt` of the `E`s, end `= q + 16|cs|`, `Owned m sp q (16|cs|)`; `WordsAt` of the `K`s, end, `Owned`. `PostF`: `eSum ((cs.zip ks).map (eMulK ·.1 ·.2))`.
* **Why `Owned`**: `base_mul` is called twice per pair; the elements are read from the memory after earlier calls. `owned_keeps` turns `Owned` at the entry and `MemOk`'s frame into `Keeps`. The safety precondition had only `SliceW` (window, alignment), which is not enough for values.
* Site `NovelEval` 29: `coefficients` (the caller's slice) and `basis` (`novel_basis`'s fresh `Vec<K>`, `Live`, hence owned). `base_mul` through `FieldT.baseMul` with its post (`Model.baseMul`), not `dropPost`. User: `novelEvalRust`'s `sumRust ((coefficients.zip basis).map fun pb ↦ mulKE pb.1 pb.2)` (`mulKE = ofLimbsW ∘ eMulK`).

### 32 projected sum (`ESumRangeW`)

* `PreF env mu prod lo hi`: `ESumRangeT.SumPreT`; range words, `lo ≤ hi ≤ 64`; `mu` and `product` `EListAt`, length words, each `Owned` at the entry sp. `PostF`: `fsum (fun _ ↦ true) (fun c ↦ eMul (ESumProjectW.psum c mu 0 16) (prod.getD c eZero)) lo hi`.
* The inner sum is called through **29's functional total contract** (`hsum (R .x8).toNat 0 16 mu`); its `PreF` at the call is discharged from the five frame stores (`rd5_c` reads the captured index back through its reference, `keeps5` keeps owned data through the stores, `Data.keep` through every `MemOk`). `hi ≤ 64` gives the inner `c < 64`. `E::mul` through `FieldT.eMul`'s post.
* Site `VerifyLayer` 42 (`0..47`, `product` from `next_scalars`, `claim.mu`): both owned (heap or frame). User: `projectedRust` (`Model/KeccakGkr.lean:346`), which is `sumRust` of the same terms in E.

## Pre conjuncts and the callers (summary)

Every `SumPreT` conjunct is the one the caller's total proof already discharges at the single site. The new conjuncts are values (`EListAt`, `WordsAt`, `HalvesAt`, length and end words, range words) the callers hold of the objects they pass, and `Owned` (18, 32), which holds for heap vectors allocated before the call (`DotOwnT.owned_of_live`) and for slots in the caller's frame. The bounds `hi ≤ 64` (31, 32), `hi ≤ 16` (29), `c < 64` (29) hold at the sites by the literal ranges. No caller is proved yet with these contracts except 32 over 29; the `Post`s are the mirrors' inline sums in limbs, so a caller needs `Model.eSum_eq` and `sumRust_eq`-style bridges.

## Not done

* **27** (`verify_layer`'s lane sum, `chunks(64).zip(eq_lane).map(e * dot(eq_z, lane))`): not attempted. Needs a functional `dot` at each chunk (`DotOwnT.specT` has `Dot.Post`, conditional on `dotRust = some`), and a spec against `atLocalRust`, whose `chunksRust`/`mapM` shape must be related to the memory chunks.
* **33** (`Form::evaluate`'s sum, two nested loops with `E::mul`): not attempted.
* **24** (`Bytecode::evaluate`'s block value, calls 26 and `base_mul` twice): not attempted; 26's functional contract (`eSumU16F`) is ready for it, and 32's proof is the template (frame stores read back, data kept by `Owned`).
* **Item 2** (`fold_row` 83, `ring_weight` 103, then `StackWeight::evaluate` 99, `RingWeight::evaluate` 100, `Subspace::at` 79) and **item 3** (`derive_config` 75): not attempted, for time. Per the coordinator, `fold_row` must be proved against P4's corrected `FoldRow.specR` (`Spec/Whir/FoldRowR`), now merged into this branch (`63d320988`); `ring_switch` has `switchSpecR`.

## Where to look hardest

* `ESumEmbedBitsW.specW` (30) is a second contract with a stronger precondition than `ESumBits.spec`; `ESumBits.spec` stays unproved (row 30 says so).
* `ESumProjectW` narrows to `hi ≤ 16`: a caller with a range past the table would be outside the contract (none exists).
* The `bit32_and` lemma: the code's `sext.w ((zext.w x13) >>> (x17 & 31)) & 1` versus `Model.bit32 e z`, for `z < 32` (`ESumFilterW.lean`).
* `ESumRangeW.rd5_c`: the inner sum's capture is read through the stored reference `top - 120 ↦ top - 128 ↦ x8`.
* The merge `63d320988`: `README.md`'s three bullets were merged by inserting P4's added text into ours; check none of P4's wording was lost.

# Batch 2

Same branch. Base `9016439c1`, merged first as `199d18ff3` (the batch-1 merge with P4 and B0). Head `99646e8aa`. Commits:

* `43a6a1031` the block value (24): `Proof/Field/ESumBlockW.lean`
* `0a7c0dcb7` `Form::evaluate`'s sum (33): `Proof/Field/ESumFormW.lean`
* `3258d29fc` `verify_layer`'s lane sum (27): `Proof/Field/ESumLaneW.lean`
* `99646e8aa` style: a line within 120 columns

Each commit also extends `Table/FieldP8P3.lean` (now 20 theorems, `F` and `W` for ten functions, each pinned by `#guard_msgs`), `notes/status.md` (rows 24, 33, 27 now A) and the README's `Proof/` bullet. The recipe is batch 1's: a functional total contract over the existing total proof, then `holds_abort_code`. The batch-1 claims (only new Lean files, no forbidden tactic, lines within 120 characters, no dashes) hold for these files too. The one difference is the `maxHeartbeats` raises below.

Evidence, after the last edit: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.FieldP8P3` gives `Build completed successfully (5218 jobs).`. Its only warnings are the pre-existing module-system ones (`ESumBlockT.lean`, `Reverse.lean`). `lean-check.sh` of each of the three new files prints nothing beyond the time.

## `maxHeartbeats` (two raises, with a reason and a measurement)

* `ESumBlockW.loop_ok`: `400000`. A single symbolic run covers three calls: the inner sum through `ESumU16W.SumFnT` (its value precondition, `HalvesAt` over three frame stores, is discharged in place) and two `base_mul`s with posts. Measured: the default `200000` times out (`(deterministic) timeout at whnf, maximum number of heartbeats (200000)`); `400000` passes.
* `ESumLaneW.loop_ok`: `800000`. It is one run over `dot` (`DotOwnT.specT` at the chunk, ten precondition goals in each of the two branches of the chunk's length) and `E::mul`. Measured: `400000` times out at the same place; `800000` passes (`lean-check`: about 20 s, 4.5 GB).
* I did not split these proofs. `rv_symT` produces every branch in one declaration, and the budget is per declaration. The comments say why, without numbers.

A second slowdown came from the context, not from the budget: `rv_symT` slows down sharply when the context holds hypotheses about `List` elements (`block[j]'h`, `BlockData`, `EListAt`). Those facts are packed into a `PLift` before the run and unpacked after it, as `ESumRangeT.entry_ok` already does.

## 24 `Bytecode::evaluate`'s block value (`ESumBlockW`)

* `BlockData env top m q block`: a bound, then for each member its word, its positions (`Spec.Walk.HalvesAt`), their count word and their `Owned` region. `PreF`: `ESumBlockT.SumPreT`, the end `= q + 32 |block|`, `BlockData` at the entry sp, the weights `EListAt` with their length word and `Owned`. `PostF`: `Model.eSum (block.map (bterm lw))`, where `bterm lw (w, pos) = eMulK (eSum (ESumU16W.terms pos lw)) w`.
* New lemmas: `kept'` (a frame keeps any word below `NEXT`, not only one 8 bytes below), `getByte_kept` and `HalvesAt.kept`. A byte owned by the caller has its doubleword below `NEXT` or at or above the top, because the top is 8-aligned. This keeps the positions' `u16`s through the three iterator stores and the calls, even though they are only 2-aligned.
* The inner sum is called through 26's functional contract (`eSumU16F`) and `base_mul` through its post.
* Site: `Bytecode::evaluate` (161, class C) calls 24 with a block of `bc.blocks` and `eq_kernel`'s low weights. `Walk.BlockAt` / `MemberAt` (`LiveVecAt`, so `Live`, so owned) give `BlockData`; `BlockData.bnd` follows from `LiveVecAt`'s `VecAt` bound. User: `Model.blockValueRust`, which is the same sum in E through `eSum_eq`, `mulKE`, `foldl_add_eq_add_sum`.

## 33 `Form::evaluate`'s sum (`ESumFormW`)

* `TermData env top m q ts`: a bound, then for each term its monomial's indices (`WordsAt`), their count word, their `Owned` region and the coefficient's limbs. `PreF`: `ESumFormT.SumPreT`, the end `= q + 40 |ts|`, `TermData` at the entry sp, the column `EListAt` with its length word and `Owned`. `PostF`: `eSum (ts.map (tval cs))`, where `tval cs (mono, c0) = mono.foldl (fun acc i ↦ eMul acc (cs.getD i.toNat eZero)) c0`. That is `Model.termValue` in limbs, with the column read `getD … 0`, as `formEvaluateRust` reads it. An index past the column panics.
* The proof keeps `ESumFormT`'s three parts: `after` (adds the term's value), `inner` (carries the running product in `a0`, `a1` across the `E::mul` calls) and `outer` (carries the sum in `s2`, `s0`). `inner` gets the term's value through a continuation (`hafter`); `outer` derives its index from `OInv`'s count, so `inner` stays generic in `(mono, c0)`.
* Site: `Form::evaluate` 146 (class D, P4's list), `self.terms` and `column`. User: `formEvaluateRust`.

## 27 `verify_layer`'s lane sum (`ESumLaneW`)

* `PreF env n c vs zs bs`: `ESumLaneT.SumPreT`; the zip's length word `n`; the chunk size `(getMem (+16)).toNat = c` (a natural number, so that `c` needs no bound); `vs`, `bs` (`n ≤ |bs|`, `Owned`) and `zs` as `EListAt` with their length words. `PostF`: `∀ s, lacc c vs zs bs n = some s → result = s`. Here `lacc` is the limbs sum of `bs[j] * dot(zs, chunk c vs j)` for `j < n`, with `chunk c vs j = (vs.drop (c j)).take c`; it is `none` wherever a `dot` is (`Model.dotRust` at different lengths, where `dot` panics).
* **Why conditional**: `DotOwnT.specT`'s `Dot.Post` is itself conditional on `dotRust = some`. The loop invariant is "where the sum so far has a value, `s1`, `s0` hold it" (`lacc_succ` peels one term).
* `dot` is called at `zs` and `chunk c vs (n - k)` (`chunk_at`: `EListAt` of a chunk from `OwnSliceT.EListAt.drop` and `Whir.EListAt.take`). The chunk's length word is checked in both branches of the code's `min`.
* Site: `VerifyLayer` 309, with `c = 64`, `claim.weights`, `eq_lane` and `eq_z` (both from `eq_kernel`, heap, so owned). User: `atLocalRust` (`Model/KeccakGkr.lean:475`). **Bridge owed to the caller**: `atLocalRust` zips `chunksRust 64 weights` with `eqLane` and uses `mapM`; relating that to `lacc` with `n = min(#chunks, |eq_lane|)` is a list lemma (`chunksRust`'s element `i` is `chunk 64 weights i`), not done here.

## Not done (batch 2)

These were not attempted, for time:

* **83 `fold_row`, against `FoldRow.specR`**. It folds the row in place: each round writes the buffer and the next round reads it. A functional version needs the buffer's list (`foldRowRound`'s intermediate lists) carried through `E::mul` and `base_mul` frames whose `Out` is the buffer. That is an `EListAt`-under-stores invariant per pair, which none of the sums needed. As with 30, it would be a windowed form `HoldsW (FoldRowT.PreT ∧ PreR) Post Out`, since `specR` has no window.
* **103 `ring_weight`, then 99 and 100**: the same obstacle. `ringWeightRust` threads `(product, values)`, with the values squared in a buffer, over two loops.
* **79 `Subspace::at`** and **75 `derive_config`**: not started.

## Where to look hardest (batch 2)

* `ESumLaneW.PostF` is conditional, unlike the other sums. A caller must show every `dot` defined, by equal lengths: the chunks of 64 against `eq_z` of 64 elements.
* The packing in `ESumBlockW.loop_ok`: the step fact `hs` inside `hpk` is stated with `M.getMem (R .x22 - 24)` (the word as the code reloads it after the inner call) and proved before the run by `kw` (`kept` through `MemOk`).
* `ESumFormW.outer`'s `hpk` derives `R' .x20 = R .x20` from `OInv`'s count and fixed `d`, so the term the continuation receives is the one `outer` started.

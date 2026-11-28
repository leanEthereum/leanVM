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
* Every `Table` theorem (`Table/FieldP8P3.lean`, 18 theorems) has `#guard_msgs in #print axioms` pinning `[propext, Classical.choice, Quot.sound]`.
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

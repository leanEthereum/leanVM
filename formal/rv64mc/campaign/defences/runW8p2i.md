# Defence: wave 8, track P2i (Keccak GKR leaves), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-partial-p2i`. Base `ccfe355ab`. Head `49cc51d8e`. Paths below are relative to `formal/rv64mc/`.

Commits (oldest first):

* `a3c197cdd` feat(formal): rv64mc instance_weights computes Model.instanceWeightsRust, windowed (Table/KeccakP8P2i) (item 1, row 140)
* `49cc51d8e` feat(formal): rv64mc specs of verify_layer's try_from_fn and from_iters against the Model (item 2, rows 141 to 143, statements only)

Item 3 (the plan for `verify_layer` 138, `Keccak::open` 139, `verify_keccak` 60) is D3 below.

## Claims common to the batch

* **No existing Lean file changed.** `git diff ccfe355ab --name-status` prints `M README.md`, `M notes/status.md` and ten added files: `Proof/Keccak/InstanceWeightsW.lean`, `Proof/Keccak/InstanceWeightsW/{Model,Vals,LoopA,Mid,LoopB}.lean`, `Spec/Keccak/{LaneWeights,NextWeights,PointSome}.lean`, `Table/KeccakP8P2i.lean`. No trusted statement, existing spec, existing contract or existing proof changed.
* **No forbidden constructs, no raised options.** `grep -rn "sorry\|admit\|native_decide\|bv_decide\|implemented_by\|^axiom\|maxHeartbeats\|maxRecDepth"` over the ten files prints nothing (exit 1). Every declaration fits the default 200000 heartbeats.
* **Axiom pins** `[propext, Classical.choice, Quot.sound]` by `#guard_msgs in #print axioms`: `Table/KeccakP8P2i.{instanceWeightsF, instanceWeightsW}`, `Proof/Keccak/InstanceWeightsW.total`.
* **Style.** A Python character count over the ten files finds no line over 120 characters and no U+2013/U+2014; each file has a module docstring.
* **Evidence, last build after the final edit**, from `formal/rv64mc`: `timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.KeccakP8P2i` gives `Build completed successfully (5324 jobs).`, exit 0 (it imports every new proof module; only the pre-existing `Proof/Field/Reverse.lean` module-system note appears). `lake build Rv64mc.Spec.Keccak.LaneWeights Rv64mc.Spec.Keccak.NextWeights Rv64mc.Spec.Keccak.PointSome` gives `Build completed successfully (4376 jobs).`, exit 0.

## D1. `instance_weights` (140) at the image, windowed (item 1)

* **What.** As tracks P3 to P3g: a functional total contract `InstanceWeightsW.FnT env p i need := ∀ s, HoldsT (PreF env s) (PostF env s) InstanceWeights.Out (Stop := AbortStop)`, with `PreF := InstanceWeightsT.PreT ∧ InstanceWeights.Pre env s` and `PostF := InstanceWeightsT.PostT ∧ InstanceWeights.Post env s`; `specW := ∀ s, HoldsW (PreF env s) (InstanceWeights.Post env s) InstanceWeights.Out` by `ofT` (`holds_abort_code`, then `Holds.mono` dropping `PostT`). Proved by `total`, `InstanceWeightsT.total` re-run with values, same cut points (instructions 64, 74, 98, 112 as pcs 128, 148, 196, 224) and the same `Total.loop` measures; each original invariant is the first conjunct of the new one.
  * `Model.lean`: `pw s n` (`powers` after `n` steps; `pw_succ`, `pw_length`, `pw_getD_succ`, `pw_getD_ne`, `powers_eq : instancePowersRust s = pw s 23` by `rfl`); `weight_eq` (weight `k` is `ESumBits.sumBits (rmfeEmbedRust[k]) (pw s 23) 0 24`); `weights_length`; `words32_eq` (by `decide`: the link's `d_c64_a72ced70_words` hold `rmfeEmbedRust`'s sixteen `u32`s); `embed_word32` (the `u32` at `D + 4 k` is entry `k`, `D` 8-aligned).
  * `Vals.lean`: `PowW s n top M` (entry `k` of `pw s n` at `top - 520 + 16 k`, `+ 8`), `WtW s q c M` (the first `c` weights at `q + 16 k`, `+ 8`), `Ones` (the prologue's `[ONE; c]`); `PowW.keep`, `PowW.step`, `PowW.init`, `PowW.load`, `PowW.elist`, `Ones.step`, `WtW.keep`, `WtW.step`, `WtW.elist`. All facts are stated over `toNat` addresses so that they survive the executor's address forms.
  * `LoopA.lean`: `AInvW := AInv ∧ x18 = (limbs s).1 ∧ x9 = (limbs s).2 ∧ PowW s (23 - j) top M`; `loopAW`: `E::mul`'s post is `eMul (entry n) (limbs s)`, turned into `limbs (pw[n] * s)` by `PowW.load` and `Model.eMul_eq`, stored by `PowW.step`.
  * `Mid.lean`: `BInvW := BInv ∧ PowW s 23 top M ∧ WtW s q (16 - j) M`; `res_keep` (`reserve` writes only the header's two words, at `top - 136`, `top - 128`, above `powers`' last word `top - 144`); `midW` keeps `PowW` through `alloc` (`call_ok`'s frame reading), the header's three stores and `reserve`, with `WtW.zero`.
  * `LoopB.lean`: `CallPre` (`ESumBits.Pre e xs 0 24`, `@[irreducible]`) and `sum_sealed` (the sum's `SumFnT` with it); `tbl_word` (entry `16 - j` read at `x19`, through `DataRef.InData.words` and `Windows.data_ok`'s alignment); `ext_rep1`; `call_pre` (the iterator at `top - 104`: `e` at `top - 108` read back through the `sw`'s doubleword, `[0, 24)`, `powers` at `top - 520` by `PowW.elist`); `loopBW`: the sum's post is `limbs (sumBits ...)`, which `weight_eq` turns into weight `16 - j`, stored by `WtW.step`; `PowW` kept through the iterator's stores, the call (`call_ok`) and the two block stores (`heap_ok`), `WtW` kept through the call by its heap frame (`keep1_2`, the block below `NEXT`).
  * `InstanceWeightsW.lean`: `post_ok` (the header `(16, q, 16)` at the slot, the weights at `q` behind it by `WtW.elist`, `Fresh` from `Buf`); `finW`; `total` (prologue: `PowW.init` of `Ones top 24` by 24 `Ones.step`s over the 48 prologue stores, then `loopAW`, `midW`, `loopBW`, `finW`).
* **Why the sealed `CallPre`.** Unsealed, `rv_symT` at the sum's call ran out of heartbeats (`(deterministic) timeout at whnf, maximum number of heartbeats (200000)`) trying to close `ESumBits.Pre`'s conjuncts over the five-store memory; sealed, the whole `loopBW` checks in about 5 s.
* **Why `rw` and not `simp only` in the local `tne` macro.** `simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega` on `(top + c1).toNat ≠ (top + c2).toNat` made the kernel report `deep recursion` (11.5 GB, 48 s; bisected to one such `have` in a scratch file); the `rw` form (`toNat_add` twice, `toNat_ofNat` twice, `omega`) checks at once.
* **Claims.** `FnT`'s precondition implies `InstanceWeightsT.PreT` and its postcondition `PostT`, so `FnT` is stronger than `InstanceWeightsT.specT` (same `Out`, same `AbortStop`). The first contract `InstanceWeights.spec` (windows-free) stays unproved.
* **Table.** `Table/KeccakP8P2i.instanceWeightsF` over `FieldT.eMul`, `RuntimeT.alloc`, `RuntimeT.handleError`, `AllocT.reserveE` (as `KeccakT6d.instanceWeights`) and `FieldP8P3.eSumEmbedBitsF` (the sum's functional contract in place of `SumT.eSumEmbedBits`); `instanceWeightsW := ofT`. Hypotheses: `hd` (clmul table), `hemb` (`RMFE_EMBED` in the static data), `hnext`, `hend`: the same environment facts as `KeccakT6d.instanceWeights`. Row 140 now A.
* **Pre at the call site.** `python3 campaign/scripts/sites2.py instanceWeights`: one site, `verify_layer` (138) step 177, `a0 = sp + 0x40` (its frame), `a1 = x21`, `a2 = x22` (the sampled `s`, `Sponge::sample`'s result). `InstanceWeightsT.PreT` is what `VerifyLayerT.total` discharges today (it takes `InstanceWeightsT.specT`, `hiw`). `InstanceWeights.Pre`: the limbs are those of `ofLimbsW (x21, x22)` for any words (`limbs_ofLimbsW`, e.g. `Proof/Field/PowersT.lean:90`), the slot's `Owned` is `PreT`'s, and `sp % 8 = 0` is the ABI's 16-alignment. 138 is class D: argued, not checked in Lean.
* **Post users.** `verify_layer` (138): `mu := instance_weights(s)` then `kappa := sum(mu)` (`sumRust`) and the returned claim's `mu`; `Model.verifyLayerRust` lines 850-851, 864. `PostT`'s `VecT` is what `VerifyLayerT` uses today; `Post`'s `VecAt EListAt` with `instanceWeightsRust s` is what a functional proof of 138 reads.

## D2. Specs of `try_from_fn` (142) and the two `from_iter`s (143, 141) against the Model (item 2)

* **What.** Three class-C statements, each `∀ ghosts, Holds env p i need Pre Post Out`, windows-free like the other specs:
  * `Spec/Keccak/LaneWeights.lean` (142): `laneWeights eqLane beta` (the 25 lane weights exactly as `Model.nextWeightsRust`'s `laneWeights`), `nextWeightsRust_eq` (by `rfl`: the model's step 5 is the products of `laneWeights`); `Pre`: the 400-byte slot `Owned`, `EListAt` of `eqLane` at `a1`, `a2 = |eqLane|`, `(a3, a4) = limbs beta`; `Post`: `EListAt m' sret (laneWeights ...)`; `Out`: the 400 bytes.
  * `Spec/Keccak/NextWeights.lean` (143): `products ws zs s e` (over `range' s (e - s)`: `ws[i / 64] * zs[i % 64]`), `products_eq` (at `laneWeights`, `0`, `1600` it is `Model.nextWeightsRust`); `IterAt` (the iterator owned, the array of 25 `ws` owned, the `Vec<E>` of `zs` and its buffer owned, `s`, `e`); `Post`: `NewVecE` (`Spec/Runtime/Vec`) of the products; `Out`: `SretVecOut`.
  * `Spec/Keccak/PointSome.lean` (141): `NewVecOptE` (as `NewVecE`, elements `ArrayAt 24 OptionEAt`); `Pre`: `SretPre`, `EListAt` of `xs` at `a1`, `a2 = a1 + 16 |xs|`, the source owned; `Post`: `NewVecOptE` of `xs.map some` (the model's `claim.point.map some`, `verifyLayerRust` line 853).
* **Why no length conditions.** The code bounds-checks every index it reads (`try_from_fn`: the lane and both shifted lanes against `a2`; the `Vec<E>` builder: `i < 25 * 64` and `i % 64 < |zs|`) and panics otherwise, so wherever it returns every `getD` read a real element; a precondition on lengths would only narrow the contract.
* **Why `Owned` sources.** The results are written into fresh blocks and the callers' slots; `Owned` (below `NEXT` or in a caller's frame) keeps the sources apart from both, which a value proof needs and every site gives.
* **Checked at `verify_layer`'s call sites** (`python3 campaign/scripts/sites2.py <link field>` and the template, steps 195-201, 366-385):
  * 141, step 201: `a0 = sp + 0x58` (138's frame: `SretPre`), `a1 = claim.point`'s pointer (`x27 + 0x20`), `a2 = a1 + (len << 4)` (`x27 + 0x28`): the claim's `point` vector, heap (`ClaimT`'s `VecT`: `Owned` below `NEXT`).
  * 142, step 375: `a0 = sp + 0xa0` (frame, 400 bytes up to `sp + 0x230`), `a1, a2` the words at `sp + 0x90`, `sp + 0x98` (the pointer and length of `eq_lane`, `eq_kernel`'s result vector at `sp + 0x88`), `a3 = x9`, `a4 = x22` (`Sponge::sample`'s `beta`).
  * 143, step 385: `a0 = sp + 0x230`, `a1 = sp + 0x248` with `[sp + 0xa0, sp + 0x70, 0, 0x640]` stored at 378-381: the array is 142's result, the `Vec<E>` at `sp + 0x70` is `eq_z` (`eq_kernel`'s result, heap buffer), `s = 0`, `e = 1600`, so `products_eq` gives `Model.nextWeightsRust`.
  Each `Pre`'s values (`EListAt` of `eq_lane`, `eq_z`, the point) come from the callees' functional posts (`eq_kernel` 137 is class C, so these are argued, not checked in Lean).
* **Post users.** All three in `verify_layer`: 141's vector is `sumcheck`'s `eq_factors` (`TM.sumcheck value 3 (claim.point.map some)`); 142's array is read only by 143; 143's vector is `linear_transpose`'s input (`linearTransposeRust (nextWeightsRust eqZ eqLane beta)`, line 863).

## D3. Plan for `verify_layer` (138), `Keccak::open` (139), `verify_keccak` (60) (item 3)

The route is the one of D1: a functional total contract per function (its `…T.PreT` and a functional `Pre`, `…T.PostT` and the functional `Post`), the total proof re-run part by part with values, each part's invariant `…T`'s invariant `∧` values, and every callee's value through its functional total contract or `HoldsT.holds_and` with a windows-free partial one. The Model mirrors exist and are proved against the statement: `verifyLayerRust` (`Model/KeccakGkr.lean:844`, `SimR.verifyLayer`), `openRust` (`:972`), `verifyKeccakRust` (`:1355`). The Post of each is "the result is the mirror's `Except.ok` value and the transcript the mirror's state", in `TranscriptAtT` (the `TM` state threaded exactly; P2h's `NextScalarsP` is the template).

### Cut points (from the total proofs, kept)

* **138** (`Proof/Keccak/VerifyLayerT/`, 6 files): `Head` (return; the product's `next_scalars(47)`), `Iota` (the checked product sum: `projectedRust claim.mu product + iota * sum mu = value`; the loop over segments by `Total.loop`), `PartsB` (grind, `sample`, `instance_weights`, `poly_eval`, `from_iter` 141, the first `sumcheck`), `PartsC` (the second `sumcheck`, `next_scalars(3)`, the two `eq_kernel`s, the layer check `atLocal * (...) = value` through the `zip(chunks)` sum 27), `PartsD` (the second grind, `sample` `beta`, 142, 143, `linear_transpose`, the result's stores). Expect each part to split once more when values are added (D1's `loopBW` needed a sealed callee pre; `PartsB`/`PartsC` have four or five value-carrying calls each).
* **139** (`Proof/Keccak/OpenT/`, 4 files): `Head` (`vec![None; slot_bits]` by `from_elem` 84, `sumcheck`, two `eq_kernel`s, the row's `memset`), `Loop` and `Inner` (three nested loops: segments, the claim's lanes, a lane's weights, each `Total.loop`), the row's `memcpy` into the result.
* **60** (`Proof/Keccak/VerifyKeccakT/`, 15 files): `Entry` (checks, grind, `samples`), `Weights`/`Last` (the weights' loop), `Layers` (first claim, the layers' loop calling 138), `Outputs` (committed outputs' opening, 139), `Inputs` (the inputs' `sumcheck`, opening, `multilinear_eval` 90), `Tail`/`Tail2`/`Tail3` (input check, result).

### Callee contracts: present and missing

| callee | used by | functional contract at the image |
| --- | --- | --- |
| `next_scalars` 44 | 138, 60 | A, windows-free `NextScalars.spec` (`TranscriptP8P2h`) |
| E::sum closures 27, 31, 32; `E::sum` copied 35 | 138 | A: `FieldP8P3.eSumLaneW`, `eSumRcBitsW`, `eSumRangeW`; `Table/Field.eSumCopied` |
| `instance_weights` 140 | 138 | **A, this batch** (`KeccakP8P2i.instanceWeightsF`) |
| `poly_eval` 108, `E::mul`, `base_mul`, `grinding_bits`, `grind_check`, `Sponge::sample`, `samples`, `next_scalar`, `dot` (`DotOwn`) | 138, 60 | A |
| `linear_transpose` 36 | 138 | A (`KeccakP8P1.linearTranspose`, windows-free, over `MemsetSpecO`) |
| `memset` 224, `memcpy` 223, `reserve` 38, `alloc`, `handle_error`, panics | 139, 60 | A (`MemsetSpecO`, `builtinMemcpy`, `ReserveSpecA`) |
| `eq_kernel` 137 | 138 (×2), 139 (×2), 60 | **missing**: C, `EqKernel.specR` (`Spec/Multilinear/EqKernelR`) unproved; total `EqKernelT` exists |
| `sumcheck` 85 | 138 (×2), 139, 60 | **missing**: C, `Sumcheck.specS`; waits on `sumcheck_round_poly` 107, which waits on `concat` 87 (P3i now) |
| `concat` 87 | 60 (and 107) | **missing**: D, P3i is proving it |
| 141, 142, 143 | 138 | **missing proofs**: specs this batch (D2); totals `FromIterOptT`, `TryFromFnT`, `FromIterET` exist to re-run |
| `from_elem::<Option<E>>` 84 | 139 | **missing**: D, no spec; total `FromElemOptT` exists |
| `multilinear_eval::<E>` 90 | 60 | **missing**: C, `Spec/Multilinear/MultilinearEvalE` unproved; total `MultilinearEvalET` |
| `verify_layer` 138, `open` 139 | 60 | the two items above |

### Batch split

1. **Leaves (one batch, any track):** 141 (re-run `FromIterOptT` with `ArrayAt 24 OptionEAt` of `xs.take j` carried: the smallest), 143 (`FromIterET` with the products carried; `E::mul`'s value; the index arithmetic is shifts), 142 (`TryFromFnT` with the lane weights; the shifted lanes' index is a multiply-high by a static word: a `decide` over the 25 lanes that it equals `alongRust (64 lane) k / 64`, `LinearTranspose.lean:758`'s pattern), 84 (spec first: `vec![None; n]`, then `FromElemOptT` re-run).
2. **`eq_kernel` 137** functional (re-run `EqKernelT` against `EqKernel.specR`'s post); it unblocks 138, 139 and 60 together, so it should run beside batch 1.
3. **`sumcheck` 85** after P3i's `concat` and `sumcheck_round_poly` 107 (P2h's deferred item 3).
4. **138** in three batches by its parts: `Head` + `Iota` (no missing callee: `next_scalars`, 31, 32 are present, so this can start now), `PartsB` + `PartsC` (after 85, 137, 141, 140), `PartsD` + `total` (after 142, 143).
5. **139** in two batches: `Head` (after 84, 85, 137), `Loop` + `Inner` + `total`.
6. **60** last, in three or four batches following its parts (`Entry`..`Weights`/`Last` can start once 137 is in; `Layers` needs 138, `Outputs` 139, `Inputs` 85 and 90, `Tail*` and `total` at the end).

## Not done

* **Proofs of 141, 142, 143** (item 2 asked for specs; the proofs are batch 1 of D3). Not attempted, to leave room for item 3. No obstacle known beyond the work: the totals exist and D1's pattern applies; 142 also needs the multiply-high lemma.
* **The first contract `InstanceWeights.spec`** (windows-free) is not proved; only the windowed `specW` and `FnT`.
* The three new specs' preconditions are argued at their one site each, not checked in Lean (their caller 138 is class D).

## Where to look hardest

* `LoopB.call_pre`: that `CallPre`'s four memory reads are of the memory the executor builds (`simp only [w32 hal] at *` turns the `sw` into the doubleword store at `top - 112`; the lemma is stated over exactly that term) and that the `u32` read back is the table entry (`ext_rep1`, `sext_w`, `tbl_word`).
* `Mid.res_keep`: `reserve`'s `out` is the header's two words only (its `hout` is closed by the same `simp only [GrowOut, ...]` as `InstanceWeightsT.mid`), and `powers` end at `top - 144 + 8 = top - 136`, so `PowW.keep`'s bound `a < top - 136` excludes them.
* `LoopB.loopBW`'s `hWm`: the weights stored so far kept across the sum by `keep1_2` (`a < next` of the pre-call memory, equal to `NEXT` at `M` by `iter_ok`'s `nX`), and across the iterator's stack stores by `rX`.
* `InstanceWeightsW.total`'s `case ones`: the 24 `Ones.step`s consume exactly the 48 prologue stores (`1#64` at `sp + 8 + 16 k`, `0#64` at `sp + 16 + 16 k`); the base `Ones.zero` is over the saved-register stores below.
* `Spec/Keccak/LaneWeights.laneWeights`: transcribed from `Model.nextWeightsRust`'s `let laneWeights`, and `nextWeightsRust_eq` checks it is the same term (`rfl`).

## Coordinator note (merge)

Review R1-1: `LaneWeights.Pre` now also asks `eq_lane` owned (`env.Owned m sp a1 (16 len)`): the template writes its own frame before reading it, so an `eq_lane` there would be clobbered; at the one call site (step 375) it is `eq_kernel`'s fresh heap block. R1-2: `concat` 87 is merged (`e5e2e5a1e`), and `multilinear_eval` 90 is in progress in track P3j. R1-3: the legend says 140's partial contract reads the table's contents.

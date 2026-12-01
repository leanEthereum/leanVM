# Defence: wave 8, track P2j (Keccak GKR), batch 2

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-partial-p2j`. Base `d289e478f`. Head `e7ef327ca`. Paths below are relative to `formal/rv64mc/`.

Commits (oldest first):

* `a46dcb8e7` feat(formal): rv64mc Vec<Option<E>> from_iter over Some builds xs.map some, windowed (Table/KeccakP8P2j) (item 1, row 141)
* `ab9d9d2cc` feat(formal): rv64mc verify_layer's Vec<E> from_iter builds the products, windowed (Table/KeccakP8P2j) (item 1, row 143)
* `e8616517e` feat(formal): rv64mc verify_layer's try_from_fn computes the lane weights, windowed (Table/KeccakP8P2j) (item 1, row 142)
* `e7ef327ca` feat(formal): rv64mc spec of verify_layer against Model.verifyLayerRust (statement only) (item 2, row 138)

## Claims common to the batch

* **No existing Lean file changed.** `git diff d289e478f --name-status` prints `M README.md`, `M notes/status.md` and five added files: `Proof/Runtime/FromIterOptW.lean`, `Proof/Runtime/FromIterEW.lean`, `Proof/Keccak/TryFromFnW.lean`, `Spec/Keccak/VerifyLayer.lean`, `Table/KeccakP8P2j.lean`. No trusted statement, existing spec, existing contract or existing proof changed.
* **No forbidden constructs.** `grep -rn "sorry\|admit\|native_decide\|bv_decide\|implemented_by\|^axiom"` over the five files prints nothing (exit 1). `decide +kernel` is used once (`TryFromFnW.shifts_fin`).
* **Raised heartbeats** (each with a comment saying why, measurements in the commit messages): `FromIterEW.loopW` 2000000, `tailW` 1000000, `total` 2000000 (the budgets of the `FromIterET` declarations they re-run; `total` timed out at the default 200000); `TryFromFnW.bodyW` 600000 (`TryFromFnT.body` has 400000; at 400000 the tail branch's `rv_closeT` timed out, measured).
* **Axiom pins** `[propext, Classical.choice, Quot.sound]` by `#guard_msgs in #print axioms`: `Table/KeccakP8P2j.{pointSomeF, pointSomeW, nextWeightsF, nextWeightsW, laneWeightsF, laneWeightsW}`, `FromIterOptW.total`, `FromIterEW.total`, `TryFromFnW.total`.
* **Style.** A Python check over the five files finds no line over 120 characters and no U+2013/U+2014; each file has a module docstring.
* **Evidence, last build after the final edit**, from `formal/rv64mc`: `timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.KeccakP8P2j Rv64mc.Spec.Keccak.VerifyLayer` gives `Build completed successfully (5218 jobs).`, exit 0; its only two warnings are the pre-existing module-system notes (`Proof/Field/...`), none from the new modules. `lean-check.sh` times: `FromIterOptW` about 20 s, 4.2 GB; `FromIterEW` about 50 s, 7.0 GB; `TryFromFnW` about 19 s, 5.2 GB.

## Shape of every functional contract here (as `InstanceWeightsW`)

`FnT := ∀ ghosts, HoldsT env p i need (PreT ∧ Spec.Pre) (PostT ∧ Spec.Post) Out AbortStop` (142's `PostT` is `True`, so its post is `LaneWeights.Post` alone), `specW := ∀ ghosts, HoldsW (PreT ∧ Spec.Pre) Spec.Post Out` by `ofT` (`holds_abort_code`, then dropping `PostT`). Each proof copies the total proof's parts and threads one extra invariant conjunct (the values written so far); every original invariant is the first conjunct of the new one, every cut point and `Total.loop` measure unchanged. The first windows-free contracts (`PointSome.spec`, `NextWeights.spec`, `LaneWeights.spec`) stay unproved.

## D1. `Vec<Option<E>>::from_iter` over `Some` (141), `Proof/Runtime/FromIterOptW`

* **What.** `LInvW := LInv ∧ R .x13 = 1 ∧ ArrayAt 24 OptionEAt M q ((xs.take (|xs| - (k + 1))).map some)`. Lemmas: `src_keeps` (an `Owned` range is kept by a frame writing only stack and allocations: every case of `MayWrite` is excluded by `Owned` and the layout), `elist_read`, `arr_step` (the pass's three stores `1`, `c0`, `c1` at `q + 24 j` append `some e`), `arr_keep`, `post_ok` (the header copied to `sret` gives `NewVecOptE`), `loopW`, `tailW`, `total`.
* **Why `x13 = 1` in the invariant.** The tag stored is `x13`, set once before the loop head; `LInv` did not track it.
* **Why no `subst` of `n = |xs|`.** Substituting `n` by `xs.length` made `rv_closeT` leave the exit's frame and capacity goals open (it closes them with `n` a variable); the relation is kept as `hnl`.
* **Why the exit's `hfin`.** Elaborating `post_ok` after the executor's run timed out the declaration; it is built before the run and hidden as `True → _`.
* **Pre at the call site** (`sites2.py fromIterOptionE`-equivalent: the template of 138, step 201): `SretPre` and `FromIterPreT` as today; `EListAt` of `claim.point` (a `ClaimT` vector), `a2 = a1 + 16 |point|` (the code passes `ptr + (len << 4)`), `Owned` (heap buffer below `NEXT`). 138 is now class C, so argued.
* **Post users.** `verify_layer`'s first `sumcheck`'s `eq_factors` (`TM.sumcheck value 3 (claim.point.map some)`).

## D2. `Vec<E>::from_iter` of the products (143), `Proof/Runtime/FromIterEW`

* **What.** `LInvW := LInv ∧ EListAt M q ((products ws zs s.toNat (R .x19).toNat).map limbs)`. `products_succ` (one more index appends `ws[i/64] * zs[i%64]`), `elist_step` (two stores append an `E`), `getD_lt`, `pass_ok` (the pass: the array's element `i / 64` (`(i >>> 6) <<< 4`) and the vector's `i % 64` (`(i &&& 63) <<< 4`) read through the frame, both owned; `E::mul`'s post turned into `limbs (w * z)` by `Model.eMul_eq`; the block kept across the call by `keep3_2`), `post_okE`, `loopW`, `tailW`, `total`.
* **Why no length hypotheses.** `i % 64 < |zs|` is the code's own bounds check (`hc_3`, against `vecLen = |zs|` by `VecAt.len_eq`); `i / 64 < 25` follows from `i < 1600` (`idx_lt`).
* **Why the values hidden as `True → _`.** With `hws`, `hzs` and the array fact in the context the loop's executor run timed out at 2000000 heartbeats; hidden, it fits.
* **Ghost `Nat`s.** `NextWeights.Pre` gives `m.getMem (it + 16) = ofNat s`, `s < 2 ^ 64`; `loopW`/`tailW` take `s.toNat = sN` (`subst`).
* **Pre at the call site** (138 step 385): unchanged from batch 1's D2 (array at `sp + 0xa0`, 142's result in 138's frame; `eq_z` at `sp + 0x70` and its heap buffer; `s = 0`, `e = 1600`), so `products_eq` gives `Model.nextWeightsRust`.
* **Post users.** `linear_transpose`'s input in 138.

## D3. `try_from_fn` of the lane weights (142), `Proof/Keccak/TryFromFnW`

* **What.** `ArrW eqLane beta top j M` (the frame's array at `top - 504` holds the first `j` weights), `LInvW := LInv ∧ x21 = x22 ∧ x23 = c5 ∧ ArrW (x22)`, `BInvW := BInv ∧ x21 = x22 ∧ x10.toNat = alongRust (64 lane) 4 / 64 ∧ x11.toNat = alongRust (64 lane) 3 / 64 ∧ x23 = c5 ∧ ArrW`, `TInvW := TInv ∧ ArrW 25`.
  * `shifts_fin` (`decide +kernel` over `Fin 25`) and `shifts_ok`: on each of the four paths (residue zero or not, residue below 2 or not) the code's `mulhu` arithmetic with `c5 = 0x3333333333333334` gives the two shifted lanes, i.e. the multiply-high index equals `alongRust`'s, as the brief asks.
  * `weight_eq`: `E::mul(beta, B)`, `xor A`, `E::mul(beta, _)`, `xor L` is `limbs (L + beta * (A + beta * B))` (`eMul_eq`, `eAdd_eq`, `ring`).
  * `lane_ok`: the three elements read through the frame (`eq_lane` owned, `src_keeps`), base and `beta` from the frame slots (`BInv`'s), the weight appended to `ArrW` after the two calls (which keep the caller's frame).
  * `copy_ok`: `memcpy`'s byte copy of 400 bytes from the array to `sret` (both 8-aligned) gives `EListAt` at `sret` (`CloneUsizeF.word_of_copy`).
  * `loopW` takes the body as a hypothesis (`hbody`) so that `total` ties `loopW` and `bodyW` without changing their order.
* **Why `x21`, `x23` in the invariant.** The shifted lanes read `x21 &&& 255` and `x23` (the static word); `LInv` tracked neither.
* **Executor pitfall found (not fixed in `Tactic/`).** `all_goals try rv_closeT` followed by later goals made the kernel report `unknown constant '...loopW._proof_1_8'`: `rv_closeT` caches auxiliary arithmetic lemmas (`arithCache`), and a `try` that rolls back the environment leaves the cache naming a lemma that no longer exists. Fixed here by not wrapping `rv_closeT` in `try` (the extra goals are closed by terms before it). Worth a note in `PROVING.md` or a fix in the executor.
* **Pre at the call site** (138 step 375, batch 1's D2 and the merge's R1-1): `sret = sp + 0xa0` (400 bytes, 138's frame), `eq_lane` `eq_kernel`'s fresh heap block (owned), `a2` its length, `beta` in `a3`, `a4`.
* **Post users.** 143's array (`ws`).

## D4. `verify_layer` (138): spec only (item 2)

* **What.** `Spec/Keccak/VerifyLayer.lean`: `ClaimAt env m a c` (`keccak::Claim`: `mu`, `point`, `weights` at `+0`, `+24`, `+48` each `LiveVecAt env 16 EListAt`, `value`'s limbs at `+72`, offsets from `Layouts.KeccakClaim`); `Pre env t c := TranscriptAt (a1) t ∧ NextScalar.SlotArgs env 88 ∧ ClaimAt (a5) c ∧ InFrame sp (a5) 88 ∧ Apart claim slot ∧ Apart claim transcript`; `Post` matches `(verifyLayerRust ⟨a2, a3⟩ a4 c).run t`: `some (c', t')` gives `ClaimAt (a0) c' ∧ TranscriptAt (a1) t'`, `none` the niche tag `2^64 - 1` at the slot; `Out` is `NextScalar.Out 88` (the total contract's `Out`). Row 138 D to C.
* **Pre at the call sites** (`python3 campaign/scripts/sites2.py verifyLayer` and the template lines 560-621, 660-695 of `Gen/Tmpl/Verifier/Keccak/VerifyKeccak.lean`): two sites, steps 263 and 300 of `verify_keccak` (60): `a0 = sp + 0x560`, `a1 = x27` (the transcript, `verify_keccak`'s argument, a caller's frame), `a2 = x19`, `a3 = x20`, `a4 = 0` then `x26`, `a5 = sp + 0x98` then `sp + 0xf0` (the claim copied into the frame before each call). So the slot and the claim are in a caller's frame (`InFrame`), apart (`0x98 + 88 < 0x560`, `0xf0 + 88 < 0x560`), apart from the transcript (another frame). The claim's vectors are heap buffers (`eq_kernel`'s result for the first `mu`, earlier results in the loop), so `LiveVecAt` holds; `ProofSafe` and the transcript's state are as at `verify_keccak`'s other transcript calls. Argued; 60 is class D.
* **Post users.** `verify_keccak`'s layer loop: the next claim is the result moved to `sp + 0xf0` (its vectors `LiveVecAt`), the transcript threaded.
* **Why `LiveVecAt` and not `Fresh` in the result.** The caller reads the result's values and allocates afterwards; `Live` (below `NEXT` at `m'`) already keeps them apart from later allocations; freshness is not used by the mirror.

## Not done

* **`verify_layer` (138) `Head` and `Iota` with values.** Obstacles:
  1. **`Iota` has a missing callee**, contrary to batch 1's plan D3 ("no missing callee"): `VerifyLayerT/Iota.lean`'s `p86` calls `eq_kernel` (137) on the segment point (`iotaRust` folds over `eqKernelRust (claim.point.drop packBits)`), and 137 has no functional contract (C, `EqKernel.specR` unproved). So the checked product check's value (`projectedRust claim.mu product + iota * sum mu = value`) cannot be derived yet.
  2. **`Head` alone** (return, `next_scalars(47)`, the product's header, the branch on `checked`) needs the 138 contract's invariant shape fixed first; the spec is now written (D4), but threading `TranscriptAt` (the windows-free partial vocabulary) beside the total proof's `TranscriptAtT` through `p40`'s `next_scalars` (`NextScalars.spec`, windows-free, combined with `NextScalarsT` by `HoldsT.of_holds_out`) was not attempted within this batch.
* **The first windows-free contracts** of 141, 142, 143 are not proved; only the windowed `specW` and `FnT`.
* The new specs' and contracts' preconditions are argued at their sites (callers 138 and 60 are class C and D), not checked in Lean.

## Where to look hardest

* `TryFromFnW.shifts_fin`: that the four statements are exactly the executor's four paths (the bullets in `loopW` match each goal's `hc_2`/`hc_4` polarity by elaborating `hsh.k hc` without an expected type, so a wrong pairing fails rather than silently unifying), and that `alongRust (64 * l) k / 64` is the spec's index (`LaneWeights.laneWeights` uses `Model.alongRust (64 * lane) 4 / 64` and `3 / 64`).
* `TryFromFnW.lane_ok`'s `hv`: the order of `xor` and `E::mul` arguments (`eMul (beta) (B)`, then `xor A`, `eMul (beta) _`, `xor L`), against the template's instructions 64 to 75, and `weight_eq`'s `ring` step.
* `FromIterEW.pass_ok`: the index arithmetic `(i >>> 6) <<< 4 = 16 (i / 64)` and `(i &&& 63) <<< 4 = 16 (i % 64)`, and that the bound used for `i % 64 < |zs|` is the code's check (`hc_3`), not an assumption.
* `FromIterOptW.src_keeps`: the case analysis of `MayWrite` (stack, new allocations, `NEXT`, `out = F`) against `Owned`'s two cases.
* `Spec/Keccak/VerifyLayer.lean`: fidelity (argument registers from `VerifyLayerT/Head.lean`'s `Kp`: `a5` claim, `a4` step, `a3` depth, `a2` log steps, `a1` transcript, `a0` result; field offsets from `Gen/Layouts.lean`'s `KeccakClaim`; the `Err` niche from `ResultKeccakClaim`).

# Defence: wave 8, track P2l (Keccak GKR), batch 4

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-partial-p2l`. Base `cc56f7993`. Head `a1b9b4936`. Paths below are relative to `formal/rv64mc/`.

Commits (oldest first):

* `b585c0100` feat(formal): rv64mc eq_kernel unconditional over P3k's from_elem::<E> and Scaler::new (Table/MultilinearP8P2l) (item 1, row 137)
* `1b7c92496` feat(formal): rv64mc verify_layer's segment count and iota loop with values (VerifyLayerW/Segs, Loop) (item 2, row 138)
* `738e1c2a1` feat(formal): rv64mc verify_layer's kappa and product check with values (VerifyLayerW/Check) (item 2)
* `4e294c189` feat(formal): rv64mc verify_layer's corrected functional contract with the step bound (VerifyLayerW.FnTS) (finding)
* `a1b9b4936` docs(formal): rv64mc verify_layer's step bound against the callers' steps; row 138 names FnTS

## Claims common to the batch

* **No existing Lean file changed.** `git diff cc56f7993 --name-status` prints `M README.md`, `M notes/status.md` and five added files: `Proof/Multilinear/EqKernelWF.lean`, `Table/MultilinearP8P2l.lean`, `Proof/Keccak/VerifyLayerW/{Segs,Loop,Check}.lean`. No trusted statement, existing spec, contract or proof changed.
* **No forbidden constructs, no debugging leftovers.** `grep -n "sorry\|admit\|native_decide\|bv_decide\|implemented_by\|^axiom\|trace_state\|count_heartbeats"` over the five files prints nothing. `bv_omega` (omega after a `BitVec` to `Nat` simp, not `bv_decide`) is used in `Segs.idx_init`, `idx_step`.
* **Raised heartbeats** (each with a reason comment; measured by a copy with `#count_heartbeats in` in place of the option, `scratchpad/runW8p2l/HB_Check.lean`): `Check.p264W` 400000 (uses 219954), `Check.p286W` 400000 (uses 284402), `Check.p294W` 400000 (uses 289380). The cost is the one load of a claim word, as in the safety parts `VerifyLayerT.p264`, `p286`, `p294`, which carry the same raise. Every other declaration fits the default (`p112W` 55645, measured while tuning; the rest compile under the default with no option).
* **Axiom pins** `[propext, Classical.choice, Quot.sound]` by `#guard_msgs in #print axioms`: `EqKernelW.totalF`, `Table/MultilinearP8P2l.{eqKernelF, eqKernelW}`, `VerifyLayerW.{VI.keep, p112W, p174W, l200W, l206W, l236W, loopW, run_check, e548W, p260W, p264W, p266W, p274W, p286W, p294W}`; `VerifyLayerW.idx_toNat` pins `[propext, Quot.sound]`.
* **Style.** A Python check over the five files finds no line over 120 characters and no U+2013/U+2014; each file has a module docstring.
* **Evidence, last build after the final edit**, from `formal/rv64mc`: `timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Keccak.VerifyLayerW.Check Rv64mc.Table.MultilinearP8P2l` gives `Build completed successfully (5604 jobs).`, exit 0 (log `scratchpad/runW8p2l/build7.log`); the only warning is the pre-existing module-system note of `Proof/Field/Reverse.lean`. `Check` imports `Loop`, `Segs`; `MultilinearP8P2l` imports `EqKernelWF`.

## D1. `eq_kernel` (137) unconditional (item 1, review R1-1)

* **What.** `Proof/Multilinear/EqKernelWF.lean`: `EqKernelW.totalF`, `EqKernelW.total`'s proof verbatim with `hfe : Runtime.FromElemEW.FnT` (P3k) in place of `EqKernelW.FromElemFn`. The only change is the three lines that read the initial buffer: `have hv : EListAt m1 (m1.getMem (regs .x10 + 8#64)) _ := hret1_24` (`FromElemEW.Post` is `EListAt` at `vecPtr`, which is `getMem (sret + 8)` by `rfl`) in place of `obtain ⟨q', hv, -⟩ := hret1_24` and `hv.ptr_eq`, `hv.elems` from `NewVecE`.
* **Why the adapter is a second entry and not a conversion.** `FromElemEW.Post` lacks `cap = n`, which `NewVecE`'s `VecAt.cap_eq` asks (review check 4), so `FromElemEW.FnT` does not imply `FromElemFn`. `total` uses only the pointer and the elements, so restating the entry costs nothing and `FromElemEW` stays unchanged.
* **Table.** `Table/MultilinearP8P2l.eqKernelF` over `FieldP8P3k.fromElemEF`, `MultilinearP8P3k.scalerNewF` (the drop-in for `MultilinearT6f.scalerNew ... hsn`), `MultilinearT.scalerMul`, the panics; `eqKernelW := ofT`. Hypotheses: `hd` (clmul table), `hdiv` (`Scaled::new`'s constant, `InData`), `hnext`, `hend`, the legend's environment facts only. Row 137's open hypotheses become `env; clmul table; data: Scaled::new constant (InData)`; the P2k table (conditional on 58, 96) stays as the earlier form.
* **Pre and Post.** Unchanged from D1 of `runW8p2k.md` (same `FnT`).

## D2. Finding: `VerifyLayer.spec` and `VerifyLayerW.FnT` are false for a step near `2^64`

* **What the binary does.** Instructions 91 to 99 and 127: the round constant's index is `s6 = !step + depth`, then `s6 += depth` per segment, so `depth * (segment + 1) - step - 1` wrapping mod `2^64`; instruction 102 checks `23 <u s6` (panic) and 103 loads `KECCAK_RC[s6]`. `Model.iotaRust` takes the index in `ℕ` with truncated subtraction.
* **Counterexample.** `Segs.step_wrap` (by `decide`): at depth 1, step `2^64 - 1`, the first segment's wrapped index is `1` (passes the bounds check), the model's is `0`, and `KECCAK_RC[1] ≠ KECCAK_RC[0]`. The segment count at depth 1 is 24 and `eq_kernel`'s vector is never empty, so the loop takes that segment: `iota` differs, and the check against `claim.value` can accept where the model rejects or the reverse. `VerifyLayer.Pre` and `PreT` put no bound on `a4`.
* **Corrected contract.** `Check.FnTS`: `FnT` with `(regs .x14).toNat < 2^63` added to the precondition. `idx_toNat` proves that under it every index the bounds check passes is the model's (`d * (w + 1) ≤ 576`, so a wrapped value is above `2^63 > 23`). The parts that need it (`l206W`, `loopW`) take `hstep` as a hypothesis.
* **Callers.** `verify_keccak` (Rust `keccak.rs:274-276`) calls with `step = 0` then `step in 1..shape.depth`, below the depth (`KECCAK_DEPTH = 12` at the image), so the bound holds at both call sites (263, 300); argued, not checked in Lean (the callers are not at this stage).

## D3. The values carried, the segment count, `iota` (`VerifyLayerW/Segs`)

* **What.** `VI env top regs m M t c pr t1`: exactly the existential body `p98W` hands on (the rest `afterProduct pr` at a checked `t1`, `PrV`, the projected limbs at `sp + 0x18`, `sp + 0x10`, `SegW`), so `p98W`'s output is `p112W`'s input with no conversion. `KeepV top n M M'`: memory agrees below `n`, from `top` on, and at the seven value words (`top - 704`, `- 696`, `- 672`, `- 664`, `[top - 136, top - 112)`); `keepV_trans`, `keepV_store`, `keepV_rd`; `segW_keep`, `VI.keep` (rest by `tr_keep`, product by `prv_keep`, projected words, `SegW`'s header and buffer below `NEXT`).
* **Why `KeepV` lists single words.** `p112W` stores `Saved1` at `sp + 0x20` (`top - 688`), between the projected value and the product's header; a window `[top - 704, top - 656)` would not be kept (found while proving `p112W`).
* **Segment count.** `segTab`, `segments_val` (for `depth ≤ 24`, `interval_cases` and `decide`), `seg_zero` (past 24, the first `takeWhile` test fails; `depth < 2^64`), `segments_le`.
* **Index and constant.** `idx_init`, `idx_step`, `idx_toNat` (D2), `rc_words` (`decide`), `rc_val` (`KECCAK_RC[x]` from `RcTab` and `env.Static`).
* **`iota`.** `iotaF` (the model's fold step), `segList`, `iotaAt w` (the fold over the first `w` of `zipIdx.take segments`), `iotaAt_zero`, `iotaAt_succ`, `iotaAt_full` (at `w ≥ segments` or `w ≥ len`, `Model.iotaRust`, by `rfl` after `take_of_length_le`).

## D4. The segment count and the loop (`VerifyLayerW/Loop`)

* **What.** `p112W` (56 to 86): the stores of `Saved1` and their `KeepV` (`keepV_frame`) computed before the executor; to 174 with `J87W` (`s11 = segments`, `depth ≤ 24`), the count per branch from the branch facts (converted to `ℕ` by one `simp` and `omega` after `segments_val`); to 260 with `G0W` and `iota = 0` (`seg_zero`, `iota_zero`). `p174W` (87 to 99): `LV 0` (`s4` the weights' pointer, `s5 = 16 len`, `s6 = idx 0` by `idx_init`, `iota = 0`). `l200W`: `s5 = 0` gives `w ≥ len` (`16 len < 2^64`, `lv_len`) and `iotaAt_full`; the bounds-check panic by `hpb`; else `LInvA ∧ LV w`. `l206W`: `KECCAK_RC` at the model's index (`rc_val`, `idx_toNat`, `hstep`, `w < 24`), the segment's weight from `SegW`'s `EListAt` (`EqKernelW.elist_get`), `E::sum` through `ESumRcBitsW.SumFnT` (its `PreF`'s memory facts after the five frame stores: the constant, the claim's weights' pointer and length, `EListAt` kept by `KeepV`), `bsum_eq` turning its value into `rcSum`. `l236W`: `E::mul` (`EMulT.specT`, whose post is `EMul.Post`), `iota_step` (`iotaAt_succ`, `eAdd_eq`, `eMul_eq`, `xor_comm`), the cursor, bytes and index on (`idx_step`); to 200 with `LV (w + 1)` or to 130 with `w + 1 = segments` and `iotaAt_full`. `loopW`: `Total.loop` on `k` with `LInv k ∧ ∃ w, LV w`.
* **Pre at the callee sites.** `ESumRcBitsW.PreF` at `l206W`: `SumPreT` as in `VerifyLayerT.l206` (`wr`, `w0`, `w8`, `hwt`); `c` the loaded word (stored at `sp + 0x230`, pointed to by `sp + 0xa0`), `lo = 0`, `hi = 64` (closed by the executor), the weights from `claimAt_keep`. `EMul`: no precondition.
* **Post users.** `G0W` (`iota = Model.iotaRust`) is `p260W`'s input.

## D5. `kappa` and the check (`VerifyLayerW/Check`)

* **What.** `p260W`, `p264W`: `VerifyLayerT.p260`, `p264` with `VI` and `IotaV` carried (no store). `p266W`: `ESumCopiedSafeT.SafeT` and `Spec.Field.ESumCopied.spec` combined by `HoldsT.of_holds_out` (`Table/Field.eSumCopied` discharges the second at the image); its `Pre`: `EListAt M (claim.mu's pointer)` from `claimAt_keep`, the end `ptr + len <<< 4 = ptr + ofNat (16 len)`; post `kappa = limbs (sumRust mu)` by `limbs_sumRust`. `p274W`: `iota * kappa` by `eMul_eq`. `p286W`, `p294W`: the code compares `prod ^^^ proj` with `claim.value`'s limbs (`value_at`, from `claimAt_keep`); `limbs_checkSum` writes `limbs (projected + iota * kappa)` in the same form. A differing limb: `run_check` (`afterProduct_checked` and `TM.require`) gives `run = none`, to `e548W` (`Err` stored, `Post`'s `none` branch). Both agreeing: `eq_of_limbs` gives the model's condition, `run_check` the rest `afterCheck pr` from `t1`, at 306 with `G1` and `PrV`, exactly `p58W`'s unchecked continuation (the join).
* **Claim.** From `p98W`'s output at 112 to 306 or the `Err` return, the checked branch now carries `Rest`; with `Head` and `Iota` the whole of step 1 is covered with values.

## Not done

* **`PartsB`, `PartsC`** wait on `sumcheck` (85, class C); `PartsD` (from `eq_z`'s result on) and `total` follow. Item 3 (whatever of `PartsD` does not wait on `sumcheck`) was not started: the budget went to item 2, interrupted once by the API spend limit.
* **`FnTS` is stated, not proved**; its proof needs the parts above. The step bound at `verify_keccak`'s two call sites is argued from the Rust (D2), not checked in Lean.
* `idx_toNat`'s bound is `step < 2^63`, stronger than needed (`step < 2^64 - 576` would do); chosen for a simple caller obligation.

## Where to look hardest

* `Segs.step_wrap` and D2: that the wrapped index is the binary's (instructions 91 to 99, 127) and that the finding is real; `idx_toNat`'s hypotheses.
* `Segs.KeepV` against every store in `p112W`, `l206W` (`top - 688`, `- 712`, `- 160`, `- 560` to `- 536`): none is a value word.
* `Loop.l206W`: `hrc` (the constant is the model's) and `bsum_eq`; that `LVB`'s `x25`, `x26` are the weight at index `w`, not `w + 1` (the cursor moves before the call).
* `Loop.l236W`'s exits: `w + 1 = segments` at `s11 = 0`, and `l200W`'s `w ≥ len` at `s5 = 0`, the two ways `take` stops.
* `Check.run_check`, `p286W` and `p294W`: the `xor` order of the code (`prod ^^^ proj`) against `limbs_checkSum`, and that the `Err` paths use `ite_eq_right_iff`, the pass path both limbs.

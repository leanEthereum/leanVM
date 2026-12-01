# Defence: wave 8, track P2k (Keccak GKR), batch 3

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-partial-p2k`. Base `a96782b85`. Head `8f5c2f8a1`. Paths below are relative to `formal/rv64mc/`.

Commits (oldest first):

* `c3c4cffd9` feat(formal): rv64mc eq_kernel computes Model.eqKernelRust, windowed (Table/MultilinearP8P2k) (item 1, row 137)
* `fa6e09efe` feat(formal): rv64mc verify_layer's head with values (Proof/Keccak/VerifyLayerW) (item 2, row 138)
* `ab60a4b5b` feat(formal): rv64mc verify_layer's projected sum with values (VerifyLayerW/Iota) (item 2)
* `8f5c2f8a1` feat(formal): rv64mc verify_layer's segments through eq_kernel's functional contract (VerifyLayerW/Iota) (item 2)

## Claims common to the batch

* **No existing Lean file changed.** `git diff a96782b85 --name-status` prints `M README.md`, `M notes/status.md` and seven added files: `Proof/Multilinear/EqKernelW.lean`, `Proof/Multilinear/EqKernelW/{Vals,Loops}.lean`, `Proof/Keccak/VerifyLayerW/{Model,Head,Iota}.lean`, `Table/MultilinearP8P2k.lean`. No trusted statement, existing spec, contract or proof changed.
* **No forbidden constructs, no debugging leftovers.** `grep -n "sorry\|admit\|native_decide\|bv_decide\|implemented_by\|^axiom\|run_tac"` over the seven files prints nothing.
* **Raised heartbeats** (each with a comment saying why; measured by copies with `#count_heartbeats in` in place of the option, in the run directory as `HB_*.lean`; measurements in the commit messages): `EqKernelW.innerW` 400000 (uses 261698, 1.53x); `VerifyLayerW.p68W` 800000 (uses 513610, 1.56x; 814134 before the arithmetic facts were hidden from the executor as `True → P`); `VerifyLayerW.p98W` 400000 (uses 245763, 1.63x). Every other declaration fits the default (`outerW` 75392, `EqKernelW.total` 90011).
* **Axiom pins** `[propext, Classical.choice, Quot.sound]` by `#guard_msgs in #print axioms`: `Table/MultilinearP8P2k.{eqKernelF, eqKernelW}`, `EqKernelW.total`, `VerifyLayerW.{ret_okW, e148W, p40W, p58W, projected_eq, p68W, p86W, p98W}`; `VerifyLayerW.claimAt_keep` pins `[propext, Quot.sound]`.
* **Style.** A Python check over the seven files finds no line over 120 characters and no U+2013/U+2014; each file has a module docstring.
* **Evidence, last build after the final edit**, from `formal/rv64mc`: `timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Keccak.VerifyLayerW.Iota Rv64mc.Table.MultilinearP8P2k` gives `Build completed successfully (5552 jobs).`, exit 0; the only warning is the pre-existing module-system note of `Proof/Field/Reverse.lean`. (`Iota` imports `Head`, `Model` and `EqKernelW`.)

## D1. `eq_kernel` (137) at the image, windowed (item 1)

* **What.** `Proof/Multilinear/EqKernelW.lean`: `PreF := EqKernelT.PreT ∧ EqKernel.PreR pt`, `PostF := EqKernelT.PostT ∧ EqKernel.Post pt` (`FreshVecE` of `Model.eqKernelRust pt`), `FnT := ∀ pt, HoldsT (PreF) (PostF) (SretOut 24) AbortStop`, `specW` by `ofT` (`holds_abort_code`, dropping `PostT`). `total` re-runs `EqKernelT.total` with the same cut points and `Total.loop` measures; each invariant is `EqKernelT`'s first conjunct.
  * `EqKernelW/Vals.lean`: `init`, `outAt pt k` (the fold of `eqKernelRust` over the first `k` coordinates), `passAt r k j` (the first `j` steps of a pass); `outAt_succ`, `outAt_length` (`outAt pt |pt| = eqKernelRust pt`), `passAt_succ`, the length lemmas; `elist_get`, `elist_set` (one element of an `EListAt` read and written); `elist_step` (one pair of the inner loop: `h = s.mul(out[t])` stored at `t + half`, `out[t] + h` at `t`, exactly `Model.eqKernelStep`); `ScV` (the scaler at the stack pointer is `ScalerAt (Scaler.new r h)`, its tables, for `256 ≤ h`, past the buffer), `ScV.keep`, `ScV.tabWin` (the `TabWin` that `ScalerMulT.MulPreT` asks).
  * `EqKernelW/Loops.lean`: `OInvW := OInv ∧ EListAt q (outAt pt i)`, `IInvW := IInv ∧ EListAt q (passAt pt[i] i (2^i - j) (outAt pt i)) ∧ ScV`, `FInvW := FInv ∧ EListAt q (eqKernelRust pt)`; `pt_keep`, `pt_get` (the point read through the entry's frame), `ScV.pass`, `pass_last`, `innerW`, `outerW`.
  * `EqKernelW.lean`: `FromElemFn` and `fromElemFn` (`from_elem`'s total contract and first contract `FromElemESpec` combined by `HoldsT.of_holds_out`), `post_ok` (header and buffer give `FreshVecE`, the capacity read from `VecT`'s `RawVecT`), `init_map`, `finW`, `total`.
* **Why the scaler is generalized to an atom before the executor.** With `Model.Scaler.new r (2^i)` in the goal, `exact` of `ScalerAt` hit `maximum recursion depth` (the executor writes `top + 0x…488 + 8` as one literal); generalized to `sc`, the two goals are closed by `cases sc` and `BitVec.add_assoc`.
* **Why the scaler's tables must be past the buffer (`ScV`'s second conjunct).** The inner loop stores into the buffer; `Scaler::mul`'s value depends on the tables' contents (`ScalerAt (.table (scaledNewE r))`), so they must not be overwritten. `Scaled::new`'s total post (`ScaledNewT.PostT`, inside `ScalerNewT.PostS`) gives `NEXT ≤ vecPtr`, and `NEXT` is past the buffer (`Frm`).
* **Why `EqKernel.PreR` and not the first `Pre`.** The first contract is false (the slot may overlap the point, `Spec/Multilinear/EqKernelR`'s docstring); `PreR` adds `InFrame sp slot 24`, which makes the point (`Live`, below `NEXT`) apart from the slot, so `pt_keep` reads it through the entry's frame.
* **Claims.** `FnT`'s precondition implies `EqKernelT.PreT`, its postcondition `EqKernelT.PostT`; the first `EqKernel.spec` stays unproved (it is false).
* **Table.** `Table/MultilinearP8P2k.eqKernelF` over `fromElemFn (VecT2.fromElemE) hfe`, `MultilinearT6f.scalerNew` (over `Scaled::new`'s partial `newSpec`, `hsn`), `MultilinearT.scalerMul`, the panics; `eqKernelW := ofT`. Hypotheses: `hfe` (`FromElemESpec` of `from_elem::<E>`, row 58, class C), `hsn` (`Scaled::new`'s `newSpec`, row 96, class C), `hd` (clmul table), `hdiv` (`Scaled::new`'s constant, `InData`), `hnext`, `hend`. Row 137 C to A with open `from_elem::<E> (58), Scaled::new (96); env; clmul table; data: Scaled::new constant (InData)`.
* **Pre at the call sites** (`python3 campaign/scripts/sites2.py eqKernel`): eleven sites, every slot `sp + c` of the caller (`verify_bus_balance` 324 `sp + 0x2c8`; `Bytecode::evaluate` 27 `sp`, 32 `sp + 0x18`; `keccak::open` 78 `sp + 0x78`, 85 `sp + 0x90`; `verify_keccak` 113 `sp + 0x80`, 167 and 237 `sp + 0x560`; `verify_layer` 55 `sp + 0x248`, 251 `sp + 0x70`, 256 `sp + 0x88`), so `InFrame` holds and `EqKernelT.PreT` is what each caller's total proof already discharges. The point is a heap vector (`Live`) at every site. **Checked in Lean at `verify_layer` 55** (`p98W`, D4: the executor closed `Owned` and `InFrame`; `SliceArgs` and `Live` from the claim's point); argued at the others (their callers are class C or D).
* **Post users.** `verify_layer` (138): the segments' weights (`p98W`, `iotaRust`), `eq_z`, `eq_lane` (`PartsC`); `keccak::open` (139), `verify_keccak` (60), `Bytecode::evaluate`, `verify_bus_balance`.

## D2. `verify_layer` (138): the model cut and the head with values (item 2)

* **What.** `VerifyLayerW/Model.lean`: `checkProd`, `afterCheck`, `afterProduct` (the text of `Model.verifyLayerRust` after the product, and after the check), `verifyLayerRust_eq` (by `rfl`: the model is `nextScalars 47 >>= afterProduct`, so the pieces are the model's own text), `Rest env M a t sh st c k tk` (the transcript at `a` is `tk` and `(verifyLayerRust sh st c).run t = k.run tk`), `run_none`, `run_some`, `afterProduct_checked`, `afterProduct_unchecked`.
* `VerifyLayerW/Head.lean`: `PreF`, `PostF`, `FnT` (the functional contract of 138: `VerifyLayerT.PreT ∧ VerifyLayer.Pre t c` to `VerifyLayerT.PostT ∧ VerifyLayer.Post t c`, `Out`, `AbortStop`); `VL`; `ret_okW` (the epilogue keeps memory, so `VerifyLayer.Post` of the memory it returns with); `e148W` (`Err` of `next_scalars` stored; `Post`'s `none` branch from `run = none`); `p40W` (`next_scalars(47)` through `NextScalarsT.specT` and `NextScalars.spec` combined by `HoldsT.of_holds_out`, as the brief asks; the tag branch decides the mirror's outcome: on `Err` the mirror is `none` (a `some` would give a `VecAt` whose capacity word, below `2^63`, is the tag `2^64 - 1`), on `Ok` it is `some (pr, t1)`, the product's elements at `a1`, its length `47` (`Returns.nextScalars`) in `a0`, and `Rest (afterProduct pr) t1`); `p58W` (the header into the frame, `PrV`, the transcript kept by `TranscriptAt.stack`; the `checked` byte (`TranscriptAt.checked`, `checked_byte`) decides `t1.checked`; unchecked: `Rest (afterCheck pr) t1` by `afterProduct_unchecked`).
* **Why `Rest`.** One invariant shape for every later part: the remaining program from the current transcript state; at the return it gives `Post` by the match, at an `Err` path `run = none`.
* **Why `ProofSafe` is not a hypothesis of `p40W`.** The executor closed `SlotArgs`' `ProofSafe` from the `OwnedT` it carries; an explicit hypothesis was unused (linter).
* **Pre of `FnT`** (`VerifyLayer.Pre`) is the spec written in batch 2 (D4 of `runW8p2j.md`), argued at `verify_keccak` 263 and 300 there; `FnT` is not proved yet, so nothing new is owed by its callers.

## D3. `verify_layer`'s projected sum (item 2, `Iota`)

* **What.** `VerifyLayerW/Iota.lean`: `limbs_sumRust`, `getD_limbs`, `projected_eq` (`ESumRangeW.rsum (mu.map limbs) (pr.map limbs) 0 47 = limbs (projectedRust mu pr)`); `claimAt_keep` (the claim at `M`: its three header triples and `value` read by `claim_rd`, each word with 8 bytes of room inside the claim, so no `Keeps` of the whole 24 bytes is claimed; its buffers, below `NEXT` at the entry, by the frame, the result and the transcript being in the caller's frame); `tr_keep`; `p68W` (`E::sum` over the outer range through `ESumRangeW.SumFnT` at `mu = claim.mu`, `prod = pr`, `[0, 47)`; its value `limbs (projectedRust claim.mu pr)` in `a0`, `a1`).
* **Why `pr.length = 47` rides in `PrV`.** `ESumRangeW.PreF` asks the product owned (`Owned`, below `NEXT`); `BufT` gives `Live` only for a nonzero length; 47 comes from `Returns.nextScalars` at `p40W`.
* **Why the facts are hidden.** With the eight arithmetic facts (`hqm`, `hlm`, ...) in context the declaration used 814134 heartbeats; hidden as `True → P` and the side goals' `simp` run per side goal (`iterate 10 on_goal 1`), 513610.

## D4. `verify_layer`'s segments (item 2, `Iota`)

* **What.** `prv_live`, `prv_keep`; `p86W` (the point's length against `pack_bits`, the projected value stored at `sp + 0x18`, `sp + 0x10`); `SegW env top m M c k := FreshVecE env m M (sp + 0x248) (eqKernelRust (c.point.drop k))`; `p98W` (`eq_kernel` through `EqKernelW.FnT` at `pt = c.point.drop pack_bits`: `SliceArgs` from the claim's point by `OwnSliceT.EListAt.drop` and `x <<< 4 = 16 x`, the length word `len - pack_bits` by `toNat_sub_of_le`, `Live` from `LiveVecAt`; `pack_bits = log_steps - 4` on the return path, since a wrapped `log_steps - 4` exceeds every point length).
* **Claim.** `p98W` is a Lean check of `EqKernel.PreR` at `verify_layer`'s site 55: `Owned` and `InFrame` of `sp + 0x248` are closed by the executor.

## Not done

* **The rest of `verify_layer`'s `Iota` with values**: the segment count (`p112`, its value `shape.segments` from the depth), the loop over the segments (`l200`, `l206`, `l236`: `iotaRust`'s fold, the round constant's index `depth (k + 1) - step - 1`, `E::sum` over the constant's bits through `ESumRcBitsW.SumFnT`, `E::mul`), `kappa` (`p260` to `p266`: `E::sum` over the copied `mu`, whose functional contract is the windows-free `Table/Field.eSumCopied`, to be combined with `ESumCopiedSafeT` by `of_holds_out`), the product check (`p274` to `p294`, `e548`: `checkProd`'s comparison of both limbs, `Err` where it fails). No obstacle found beyond the work: every callee has a functional contract now; it is about as large as `p40W` to `p98W` together, and did not fit this batch.
* **`PartsB`, `PartsC`** wait on `sumcheck` (85, class C); `PartsD` and `total` follow.
* **`from_elem::<E>` (58) and `Scaled::new` (96)** are hypotheses of `eqKernelF` (open class-C partial contracts).
* The new contract's precondition (`EqKernel.PreR`) is argued at ten of its eleven sites, checked in Lean at one.

## Where to look hardest

* `EqKernelW/Vals.elist_step`: that the four stores' values (`r10`, `r11`, `M.getMem (x18 - 8) ^^^ r10`, `M.getMem x18 ^^^ r11`, the executor's own terms) are `Model.eqKernelStep`'s, and the index arithmetic `t = half - j`, high element `t + half`.
* `EqKernelW/Vals.ScV.keep` and `ScV.pass`: that the tables' buffer is past every store (`lo = q + 16 N ≤ vecPtr`), and that `Scaler::mul`'s frame keeps it (below `NEXT`).
* `EqKernelW.post_ok`: the capacity taken from `VecT`'s `RawVecT` (not the length), and `Fresh m m'` from `Frm`'s `NEXT m ≤ q`.
* `VerifyLayerW/Model.verifyLayerRust_eq`: proved by `rfl`, so `afterProduct` and `afterCheck` are the model's text; and `afterProduct_unchecked`.
* `VerifyLayerW/Head.p40W`'s two branches: the contradiction that rules out `some` on `Err` (capacity below `2^63` against the tag) and `none` on `Ok`.
* `VerifyLayerW/Iota.claimAt_keep`: every word read has 8 bytes inside the claim; the buffers' case analysis of `MayWrite` (stack, allocations, `NEXT`, `Out`: result and transcript in the caller's frame).
* `VerifyLayerW/Iota.p98W`'s `hk4`: `pack_bits = log_steps - 4` derived from the bounds check, not assumed.

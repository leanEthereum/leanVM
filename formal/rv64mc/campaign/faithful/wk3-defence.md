# Wave K3's defence, step 1 (track K: `verify_keccak`'s frozen contract, K2's close-out)

- **Worktree:** `/home/devops/leanEthereum/leanVM-t13`, branch `formal/rv64mc-faithful-wk3`, from K2's head; merged on the way: faithful `ac1f213139` (T's wt3, including `Shared.trKeepT`/`trSpongeT` and `NextScalarsC`'s capacity pin), merge `996a8c8f8a`.
- **Brief:** the coordinator's K3 brief: map, frozen `VerifyKeccakC`, fuzz, this defence, then K2's close-out (R2-1 to R2-5); the parts wait for the statement's review.
- **No part is proved yet.** What is proved: `vkFail_none` (`Keccak/VerifyKeccak/Fail.lean`), and K2's close-out lemmas `vlFail_none`, `openFail_none` and T's `*Fail_none` (`Shared/Lemmas/TranscriptFail.lean`), each pinned to `[propext, Classical.choice, Quot.sound]`; no `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`.

## 1. K2's close-out (commit `9841dbb1d2`)

| item | change |
| --- | --- |
| R2-1 | `Fail ⇒ Model none` for every K and T `Fail`: `Shared/Lemmas/TranscriptFail.lean` (`nextScalarFail_none`, `nextScalarsFail_none`, `grindFail_none`, `roundPolyFail_none`, `sumcheckFail_none`), `Keccak/VerifyLayer/Fail.lean` (`vlFail_none`), `Keccak/Open/Fail.lean` (`openFail_none`) |
| R2-2 | `VerifyLayer/PW.lean`: both raised limits at `maxHeartbeats 1000000` |
| R2-3 | `wk2-defence.md`'s warning claim names the `IntervalCases` module-system advisory in `Open/ModelC.lean`, `Open/PEntry.lean` |
| R2-4 | `status.md`: the empty `||` cells of the Open and VerifyLayer rows |
| R2-5 | `VlArgs`: `c.point.length ≤ 0x0555555555555555` (what `instance`'s window gives), was `< 2^59`; `PZ.lean`, `PAD.lean` derive `< 2^59` from it |

`VerifyLayerImage` and `VerifyLayer.Fail` rebuilt, rc 0, 6,054 jobs.

## 2. The frozen statement: `VerifyKeccakC` (`Keccak/VerifyKeccak/Defs.lean`)

`∀ t bs inst output, ContractXTH env p i need (VkPre …) (VkPost …) VkOut vkPR vkPR (fun … regs _ => vkFail (shapeOf regs) inst output t)`, two-sided over `(Model.verifyKeccakRust ⟨a2, a3⟩ inst output).run t`.

- **`depth = 12` in `Pre`** (`regs .x13 = 12#64`), not `0 < depth ≤ 24`. The image's one caller, `walk`, passes the constant `KECCAK_DEPTH = 12` (`layout::keccak_shape`). At 12 the code's `segments()` and `log2_ceil` case splits (labels 29 to 49, 341 to 361, 682 to 721) are decided: two segments, one segment bit, six slot bits; K2's callees' `step < depth ≤ 24` hold. A general depth would add a seven-way split for no caller. Open for E: discharge `depth = 12` at walk's call site.
- **`Pre`'s other conjuncts and where walk gets them.** Owns nothing. The slot (88 bytes) 8-aligned on the caller's stack and the transcript with T's `TranscSlotPre` (slot apart from the `Proof` and its blocks); the transcript's 360 bytes on the caller's stack (K2's C3, needed by `verify_layer`'s and `open`'s `Pre`). `instance`: `ESliceH`, `OffFree`, apart from the transcript and the slot where nonempty (it is read after allocations: `concat`, `eq_kernel`). `output`: rustc passes only the pointer (`&[E; 25]`), so `Pre` states `output.length = 25` and `ESliceH` at `ofNat 25`, `OffFree`, apart from both. At walk's call site (the capture's 23 calls, return `0x80008560`): slot and transcript on walk's stack, `instance` and `output` heap blocks in use.
- **`Fail` is exactly the Model's failures, in its order** (`vkFail`): the shapes' `require` passes (its failure is an `Err`, not a panic, so not in `Fail`), then `grindFail`, or past it (the `samples`, `ofOption dot` cannot fail on these shapes, so they are equalities in the chain) the inlined `next_scalar`'s `nextScalarFail` when `1 < segments`, then `vkBodyFail`: a layer (`layersFail` over `0 :: range' 1 (depth-1)`, each `vlFail`), the outputs' `open` (`vkOpenFail`), its `next_scalar`, then the pack `sumcheck`, the inputs' `open`, `next_scalars(64)` (`vkInputsFail`). `vkFail_none` proves `vkFail → Model none`; the `none` post carries `¬ vkFail`, so a `none` without panic is an `Err` in the slot.
- **Posts.** `some (o, t')`: the slot's first word not `Err`'s niche; `∃ bufs` fresh, `live'.Perm (bufs ++ live)`, `KeccakOpeningsAtH m' a0 o bufs` (new in `Shared/Repr/Keccak.lean`: inputs' point and slices, outputs `some` as `EVecAtH` plus word or `none` as the capacity niche), blocks 8-aligned; `TranscriptAtH env m' a1 t' bs`; `proofAddr` kept (walk chains the next transcript call). `none`: the niche, `live'.Perm live`, `¬ vkFail`. `VkOut`: the slot or T's `TrOut a1`.
- **`P` = `D` = `vkPR`**: `vkP a2` where `a2 = a5 ∧ 4 ≤ a2` (the `require` can pass), else 0, since the `require`'s `Err` comes before every allocation and an unbounded `a2` must not license a stop. `vkP` sums every allocation in program order (W1's convention, as `vlP`): the segment sample, the first point, the five lane samples, their kernel, the 1,600 weights, two kernels, twelve `vlP`, two `vkOpenP`, the outputs' point, `scP 3 4`, `nsP 64`, `mleP 16 4`, the inputs' point. `Pending.mleP` is a verbatim copy of F's `multilinearEvalEP` (wf3 `c3bb430bb`), since `MultilinearEvalEC` is not on faithful yet.
- **The cut predicates' Lean text is deferred to the parts** (WFcommon section 11): the map lists the 14 parts and their cut labels; each predicate is checked by `capture.py --cut` before its part is proved. The cut at `multilinear_eval` (892) states F's `f671125ee2` apartness: the slot `sp + 0x5c0` is in this frame, `mu` and `low` are heap blocks.

## 3. The map (`maps/verify-keccak.md`)

Regions V0 to V18, the frame's slots, the 17 back-edges, every panic and what excludes it under `Pre` (only 1203 and 1210, `absorb`'s assertion, are left, inside `vkFail`; 1228 `halt` is `¬ Room`), every call site with the callee's contract and where its `Pre` comes from, and the 14 parts (A to K, L1 to L3).

## 4. Fuzz (`contract-fuzz/contracts/k3.py`, `wk3_verifykeccak.py`, `run_k3.sh`)

`k3.py` ports `verifyKeccakRust` (`vk_ref`, with `vl_ref`, `open_ref`, `mle`; outcome ok, err or panic) and checks `Pre`, the post both ways, the stop (exact: `a0 = 2` only without room or where `vk_ref` panics), the `bufs`, `Out`, `P`.

- Capture, 36 fixtures plus one flip each, seed 3141: `summary: contracts k3, 72 runs, 23 calls checked, 0 failures (Pre 0, other 0), 0 shadow/ABI errors, 0 cut failures …`, rc 0 (`run_capture_k3_3141.log`).
- Scenarios, seed 3142 (`run_wk3_verifykeccak_3142.log`): the ground entry, the unchecked transcript (`Ok`, 1,250 scalars), the `require`'s `Err` (`ls:3`, `ls:30`), the stream cut at 13 points through every callee (`short:N`: an `Err` at `grind`'s nonce, the committed value, a layer, an `open`, the word, `sumcheck`, `next_scalars`), adversarial slot placement on the caller's stack (`slot:K`, the `K`-th 8-aligned place apart from transcript, proof, `instance` and `output`; `slotnext` adjacent to the transcript), heap exhaustion (`full:S`: the top hole cut to `S` bytes under a filler block, `τ` the heap's top, an allocation halts: the stop's `¬ Room`, checked in flight), and combinations. Last lines: `summary: 30 scenarios, 0 failures`, `rc=0`; the `full:` runs stop in flight (`halt 2`) with the stop accepted. The `slot:` and `slotnext` runs end in a fault in `walk` after `verify_keccak` has returned and its post was checked: walk reads the result from its own slot, which the scenario moved.
- Mutations, seed 3143, each caught (rc 1): `k3-pre-depth` (`Pre` wanting depth 11), `k3-post-slices` (the reference's first slice changed), `k3-stop-noroom` (the stop without its `¬ Room` disjunct, on `full:4096`), `k3-err-ok` (an `Err` refused), `k3-p-low` (`P` only the weights' buffer). Each log ends `summary: 1 scenarios, 1 failures`, `rc=1` (`run_wk3_verifykeccak_mut_*_3143.log`).
- **The panic disjunct is not exercised, and is not reachable from `VkPre`** (argued, not proved): `grind_check`'s bits are `grinding_bits(1 + 5) = 0`, so it neither absorbs nor sets the ground; the segment's `sample` consumes any ground the entry state holds; after it the transcript calls run in the Rust's fixed order, which never absorbs on a ground sponge (every callee's grind is followed by a sample). So `vkFail` is false on every reachable state, and the stop is only `¬ Room`. `Fail` keeps the panic disjuncts anyway: they are the callees' frozen `Fail`s, each part's stop then passes through by `vkFail`'s disjunct without a Model lemma about the transcript's order, and `vkFail_none` keeps it exact. A first mutation `k3-stop-nofail` on the `ground` entry was not caught for this reason and was replaced by `k3-stop-noroom`; a first `k3-p-low` (eleven layers in `P`) was not caught either, since the sum convention's `P` is far above the measured peak, and was replaced by the weights' buffer alone.

## 5. Open items

- Review of the frozen statement, then the 14 parts, `total`, `total_image`.
- For E: `depth = 12` and walk's side of `Pre` (slot and transcript on its stack, `instance` and `output` blocks `OffFree` and apart).
- F's `MultilinearEvalEC` and its peak land from wf3; `Pending.mleP` is then replaced by F's `multilinearEvalEP`.

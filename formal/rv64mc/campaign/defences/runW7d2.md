# Defence: wave 7, track T4, batch 2 (`keccak::verify_layer`, `keccak::open`, `verify_keccak`)

Base: 6e39b111e. Branch `formal/rv64mc-total-t4-2`, worktree `/home/devops/leanEthereum/leanVM-t4`, not pushed.

## Commits

- 93a7a1220 feat(formal): verify_layer's contract and first parts (VerifyLayerT.Base, Head, Iota)
- 10e4f556f feat(formal): verify_layer's parts (VerifyLayerT.Iota, PartsB, PartsC, PartsD)
- c8616d640 feat(formal): keccak::verify_layer total (VerifyLayerT) (138)
- (139: see "Batch 2, part 2" below when present)

How the work was done: I wrote `Base`, `Head` and `Iota` (pcs 0 to 306, the loop, the returns); three forks of this agent (same context, same lessons) wrote `PartsB` (306 to 430), `PartsC` (430 to 696) and `PartsD` (696 to the return) in parallel against the state predicates `G1`, `G3`, `G6` I fixed in `Head`; I assembled them (`VerifyLayerT.total`) and wrote the `Table` instance. Where the forks reported decisions, they are summarised below; the reviewer should read `PartsB/C/D` as my own work.

## What is done

| idx | function | contract | module | `Table` theorem | open hypotheses |
|---|---|---|---|---|---|
| 138 | `keccak::verify_layer` | `VerifyLayerT.specT` (safety; `PostT`: transcript `TranscriptAtT`/`OwnedT`, proof's address kept, result `ClaimT` unless `Err`; `Out` = result 88 bytes, sponge, stream offset; `AbortStop`) | Proof/Keccak/VerifyLayerT (+ `VerifyLayerT/Base`, `Head`, `Iota`, `PartsB`, `PartsC`, `PartsD`) | KeccakT7d2.verifyLayer | env; clmul table; keccak tables; KECCAK_RC table (new); RMFE_PROJECT; Scaled::new divisor; RMFE_EMBED; from_iter bound; lane constant; KECCAK_PI/RHO/magic, RhoAt (all InData, in the legend) |

## Decisions

### D1. The contract (`VerifyLayerT/Base.lean`)
- **What**: `ClaimT env m c := InWin c 88 ∧ c % 8 = 0 ∧ VecT c 16 ∧ VecT (c+24) 16 ∧ VecT (c+48) 16` (`mu`, `point`, `weights`; `value` at `+72`). `PreT`: transcript `TranscriptAtT` + `OwnedT`; result (`a0`, 88 bytes) `InWin`, aligned, `Owned`, `Apart` from the transcript and its proof; claim (`a5`) `ClaimT`, `Owned` 88, `Apart` from the transcript and from the result. `PostT`: transcript `TranscriptAtT`, `OwnedT`, proof's address kept, and `m'.getMem a0 ≠ -1 → ClaimT env m' a0`. `Out := NextScalar.Out 88`.
- **Why**: class D; no caller's safety reads the claim's values. The claim's `ClaimT` is exactly what the callees ask of it (each slice from its `VecT` via `vec_slice`/`tabW_of_vec`: `ESumRangeT` (mu `TabW`), `ESumRcBitsT` (claim `InWin 0x48`, weights `TabW`), `ESumCopiedSafeT` (mu `Live`), `eq_kernel` (point suffix `SliceT`, `suffix_slice`), `FromIterOptT` (point `SrcT`), `ESumLaneT` (weights `Owned`/`InWin`)). The result's `ClaimT` is what `verify_keccak`'s loop needs to call 138 again on the previous result (same predicate in and out). `Apart` claim/result: the claim's words are read through `Mem`'s frame whose `Out` contains the result (`claim_rd`); `Apart` claim/transcript: the claim is read after transcript calls that write the sponge.
- **Rejected**: functional claim (needs `next_scalars`', `sumcheck`'s, `linear_transpose`'s functional contracts).
- **Callers' use of `PostT`** (`cg.json`: callers of 138 are `[60]`): 60 uses `TranscriptAtT`/`OwnedT`/proof address for its later transcript calls, and `ClaimT` of `sp + 0x560` (after the `-1` test at its template steps 268 and 302) for the next `verify_layer` call (copied to `sp + 0xf0`) and for `open`.
- **Call-site facts for `PreT`** (`python3 campaign/scripts/sites2.py verifyLayer`: 60 steps 263 and 300): `a0 = sp + 0x560`, `a5 = sp + 0x98` then `sp + 0xf0`, `a1 = x27` (the transcript, `walk`'s frame): windows, alignment, `Owned` and the `Apart`s by frame offsets; `ClaimT` of the first claim from 60's vectors, of later ones from `PostT`. Recorded as a new obligation; 60's proof discharges it.

### D2. The invariant and the cuts
- `BaseM` (`Base.lean`) = `SavedT.MemOk` with the 13 slots and `Out`, `TranscriptAtT`, `OwnedT` at `top`, proof's address. Carried by `base_call` (callee writes frame below the slots, the result, the sponge or the stream offset), `base_none`, `base_slot'`, `base_out` (stores into the result). Frame vectors (`ProdV` sp+0x28, `MuV` sp+0x40, `EzV` sp+0x70, `ElV` sp+0x88, `SegV` sp+0x248) are kept across calls by `vec_keep3` (three header words read as before, `NEXT` not lowered) and `kept` (frame read by the call's `rd` and `getMem_setMem_off` with `decide`). Claim words through frame stores: `getMem_setMem_frame` + `claim_out`.
- Part boundaries (pc = 2 × label): 40, 58, 68, 86, 98, 112, 174, the loop at 200 (`l200`, `l206`, `l236`), 260, 264, 266, 274, 286, 294, the error returns (148, 548), 306 (`G1`), then `PartsB` to 430 (`G3`), `PartsC` to 696 (`G6`), `PartsD` to the return (pc 866, `ret_ok`).
- **The segments' loop** (`Iota.loop`): `Total.loop` on `k` = `x27`'s value (segments left to take, `≥ 1` at the head). `l200`: `x21 = 0` (vector exhausted) leaves; index `x22 > 23` is `panic_bounds_check`; `l206`: round constant read at `x19 = rc + x22 << 3` (`rc_win`, `rc_addr`), segment weight read (`seg_dw`), RcBits sum; `l236`: `E::mul`, cursors on (`seg_step`, `rc_step`), back edge only if `x27 - 1 ≠ 0`, so the measure goes `k` to `k - 1` with `k - 1 ≥ 1` (`dec_toNat`).
- The segment count (`p112`, `p174`): every depth branch gives `x27 ∈ {1, 2, 3, 4, 6, 8, 12, 24}`, or skips the loop when `depth > 24`.

### D3. `maxHeartbeats` raised on three part theorems (`Iota.p264`, `p286`, `p294`) to 400000
- Each does one load of a claim word; the executor's window `omega` over the claim's disjunctive window exceeds 200000 there (checked: fails at 200000, passes at 400000; `p260`, also one claim load, fits the default). Comment on each. Alternatives tried: cutting each load into its own part (done: that is why there are separate `p260`, `p264`, `p286`, `p294`), packing facts in `PLift`.

### D4. Lessons recorded for the campaign (executor behaviour, not bugs)
- A disjunctive hypothesis in context (a window, `SliceT`) makes every closer `omega` split: pack in `PLift` during `rv_symT`.
- A load of a non-frame word (claim, vector element) through frame stores made earlier in the same run times out at `whnf`: cut before it.
- `simp` discharges or `omega` over `BitVec.toNat_add` mod terms in a part's big context gave a kernel deep recursion after two minutes: such facts go in standalone lemmas (`frame_toNat`, `notIn`, `next_setMem_frame`).
- `bv_omega` on `x <<< 3` with negation did not finish; `rc_addr` is proved by `shiftLeft_add_distrib`, `shiftLeft_neg`, `not_eq_neg_add` and `ac_rfl`.

## Invariants of the whole change
- No existing statement changed: `git diff --stat 6e39b111e -- formal/rv64mc/Rv64mc` lists only new files; `README.md` and `notes/total-status.md` edited.
- No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by` in the new files; axioms pinned on `VerifyLayerT.total` and `KeccakT7d2.verifyLayer` (`[propext, Classical.choice, Quot.sound]`).
- Evidence: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.KeccakT7d2` -> `Build completed successfully (5680 jobs).` (Iota 36 s, PartsC 16 s, PartsD 13 s, PartsB 11 s, Head 6 s, Base 3 s); lines at most 120 characters (checked by character count); no em or en dashes.
- Ledger: row 138 `yes`; obligations about 138's sites struck (143, 142, 36, 140, 32) or annotated (141, the 6f closures' zip, `eq_kernel`, `sumcheck`, `E::sum` copied, the transcript chain, `poly_eval`); new obligation `VerifyLayerT.PreT` at 60; new legend fact `KECCAK_RC table (InData)`.

## Where to look hardest
- `ClaimT` at 60's first call: `mu` is 60's `eq_kernel` result copied to `sp + 0x98`, `point` the vector at `sp + 0x68..0x78` copied to `sp + 0xb0`, `weights` from 60's own builder; the copies need `VecT` of the copied headers. Not checked beyond the template.
- `PartsC`'s second `sumcheck`'s static `eq_factors` hypothesis is on `hi + lo` (the template's form); the `Table` instance rewrites `hi + lo = addr` by `decide` and uses `TranscriptT7b.eqFactorsStatic.2.2`.
- The `Out` of `linear_transpose` (the result's `+0x30`) is allowed by `base_call`'s `InRange (regs .x10) 88` case; the `Apart`s of `Ctx` keep the transcript out of it.

# Batch 2, part 2: `keccak::open` (139)

Head: c52dc17db. Commits: ac79f73cb (`OpenT.Base`, `Head`), 946793bf5 (`OpenT.Loop`), 03c4dd152 (`OpenT.Inner`), c52dc17db (`OpenT`, `Table/KeccakT7d2.keccakOpen`, ledger, README). Written by a fork of this agent with the same lessons.

| idx | function | contract | module | `Table` theorem | open hypotheses |
|---|---|---|---|---|---|
| 139 | `keccak::open` | `OpenT.specT` (safety; `PostT`: transcript kept, the slot's challenges `VecT` at `a0` unless `Err`; `Out := NextScalar.Out 1064`; `AbortStop`) | Proof/Keccak/OpenT (+ `OpenT/Base`, `Head`, `Loop`, `Inner`) | KeccakT7d2.keccakOpen | env; clmul table; keccak tables; Scaled::new divisor; from_elem bound (all InData, in the legend) |

- **`PreT`**: transcript `TranscriptAtT`/`OwnedT`; result (`a0`, 1064 bytes: challenges `Vec`, the row of 64 `E`, the value) in a window, aligned, `Owned`, `Apart` from the transcript and its proof; claim (`a4`) `ClaimT` (`VerifyLayerT.ClaimT`), `Owned`, `Apart` from the transcript and the result.
- **Use by 60** (steps 380, 487; result `sp + 0x560`, claim `sp + 0x98` / `sp + 0xf0`): the tag and the challenges' `VecT` (concatenated later), the transcript conjuncts for later calls; row and value read as values only.
- **Call sites**: frame or `walk` objects (offsets give windows, alignment, `Owned`, `Apart`; result `sp + 0x560 .. 0x988` apart from both claims); `ClaimT` as at `verify_layer`'s first call, or from the last `VerifyLayerT.PostT`. New obligation in the ledger.
- **Loops**: three `Total.loop`s (`inner` on the lane's weights left, `middle` on the weights left, `outer` on `count - s`).
- **Evidence**: `lake build Rv64mc.Proof.Keccak.OpenT Rv64mc.Table.KeccakT7d2` -> `Build completed successfully (5690 jobs)`; axioms pinned; no `sorry`, no raised `maxHeartbeats`.

## Not done (part 2)
- `verify_keccak` (60): done in Session 2 below.

# Session 2 (base `c52dc17db`): `verify_keccak` (60)

Head: `b3f403b8a`. Commits, oldest first: `4be34399a` (`Base`, `Calls`), `d9778eeff` (`Inv`), `160b8397e` (review R1-1: `KeccakT7d2.verifyLayer` derives `hrc` from `hk`, legend entry `KECCAK_RC table` dropped), `726ffbbfd` (`Layers`), `0a6e80093` (`Entry`), `de0851f89` (`Weights`, `Last`), `525f98048` (`TailBase`, `Tail`, `Tail2`, `Tail3`, `DotNe`), `3f7bcebe8` (`Outputs`, `Inputs`), `38bc64a40` (`Total`, `Table/KeccakT7d3`), `b3f403b8a` (ledger, README).

How the work was done: I wrote the contract (`Base`), the sealed callee contracts (`Calls`) and the cut states (`Inv`); five forks of this agent (same context) proved the parts between the cuts in parallel (R1 `Entry`, R2 `Weights`/`Last`, R3 `Layers`, R4 `Outputs`/`Inputs`, R5 `Tail*`/`DotNe`); I composed them (`Total`) and wrote the `Table` instance. The reviewer should read the parts as my own work.

| idx | function | contract | module | `Table` theorem | open hypotheses |
|---|---|---|---|---|---|
| 60 | `keccak::verify_keccak` | `VerifyKeccakT.specT` (safety; `Out` = result 88 bytes, sponge, stream offset; `AbortStop`) | Proof/Keccak/VerifyKeccakT (+ 14 part modules) | KeccakT7d3.verifyKeccak | callees' only (env; clmul; keccak tables; RMFE_PROJECT; Scaled::new divisor; RMFE_EMBED; from_iter and from_elem bounds; lane constant; KECCAK_PI/RHO/magic, RhoAt) |

## S2-D1. The contract (`VerifyKeccakT/Base.lean`)
- **What**: `PreT`: transcript (`a1`) `TranscriptAtT`/`OwnedT`; result (`a0`, 88 bytes) `InWin`, aligned, `Owned`, `Apart` from the transcript and its proof; `instance` (`a4`, `a5` elements) and `output` (`a6`, 25 elements) each `OwnSlice` (none, or owned, in a window, aligned). `a2`, `a3` (shape) any. `PostT`: transcript `TranscriptAtT`/`OwnedT`, proof address kept, `ResOk`: unless `[a0] = -1`, the point at `a0` and the slices at `a0 + 24` `VecT`, and unless `[a0 + 48] = -1` (`outputs: None`) the outputs' point at `a0 + 48` `VecT`.
- **Why**: class D, safety. `walk` (42, the only caller, `cg.json`) at template steps 541 to 589 reads the tag, the point (to `sp + 0x440`, `ring_switch`'s point header), the slices' pointer and length (`ring_switch`'s `s`: `VecT`'s `BufT` gives "none or in a window and aligned"), the outputs' tag and header (pushed into a column claim with `[4, word]`); so `VecT` of each. `OwnSlice` for the slices: what `eq_kernel` (step 237, `take 4`), `concat` (steps 102 `drop 4` and 438, its `SliceT` from `Owned`: below `NEXT` or at or above `sp`, the latter above `heapEnd`) and `dot` (step 204, `output`) need, and what `walk`'s vectors give (`OwnSlice.of_bufT`).
- **Rejected**: lengths in `PostT` (no caller safety reads them); `outputs`' word.
- **Pre at the one site** (`sites2.py verifyKeccak`: `walk` step 540, `x10 = sp + 0x2c0`, `x11 = sp + 0x98`, `x12`, `x13` from `sp + 0x2b0/0x2b8`, `x14`, `x15`, `x16` from the object at `[sp + 0x30]`): recorded as an obligation on 42 (argued, not proved).

## S2-D2. Sealed calls (`VerifyKeccakT/Calls.lean`, plus local ones)
- **What**: each call goes through a wrapper whose pre (`TrPre`, `GcPre`, `VlPre`, `OpPre`, `ScPre`, `EkPre`, `CcPre`, `DtPre`; local: `RsPre` (reserve, `Weights`), `McPre` (memcpy, `Inputs`), `MlPre`, `CrPre`, `Dt2Pre` (`TailBase`)) and post (`SaPost`, `NsPost`, `NssPost`, `VlPost`, `OpPost`, `ScPost`, `VPost`, `TrPost`, ...) are `@[irreducible]`, parametrized by the slot's literal frame offset `s` (`top + s`), side conditions by `decide`. Posts carry `BaseM` and `FK top s n` (the frame but the slot), read by `fk_rd`. Generic lemmas: `tr_post` (any `NextScalar.Out n` callee), `sret_post` (a 24-byte sret). `grinding_bits`, `baseMul`, `E::mul` (pre `True`, no memory) are called directly.
- **Claims**: the ledger's obligations at 60's calls are discharged inside the wrappers: `VerifyLayerT.PreT` at 263 and 300 (claim `sp + 0x98` built from the kernel's, the point's and the weights' headers by `vecT_of`; the loop's the previous result copied to `sp + 0xf0`), `OpenT.PreT` at 380 and 487, `sumcheck` at 450 (static `eq_factors`, hypothesis `heq` of `total`, discharged at `Table/KeccakT7d3` by `TranscriptT7b.eqFactorsStatic.2.1` after `hi + lo = addr` by `decide`), `eq_kernel` at 113, 167, 237 (237: `OwnSlice.take` of `instance` with `4 ≤ log_steps` from the check at steps 16 to 21), `concat` at 102, 438, 557, `multilinear_eval::<E>` at 522 (`SliceE` of the last claim's `mu` and of `low`), `dot` at 204 and 578, the transcript chain's calls.

## S2-D3. `dot` at step 578 (`DotNe.lean`, finding against `DotOwnT`'s use)
- `dot(row, 64, slices.ptr, slices.len)`: `next_scalars`' `OkVec` gives the slices `VecT` but not their length; with capacity and length `0`, `BufT` says nothing of the pointer, so `DotOwnT.PreT`'s `Owned` of the second slice cannot be shown. `dot`'s template (label 39) calls `assert_failed` when the lengths differ. `DotNe.neT` (a third contract of `dot`, proved over its template from `assert_failed`'s `Aborts`): from `x13 ≠ x11` it ends the run (`AbortStop`). `Tail2.pD` splits on the length: `0` (≠ 64) by `neT`, otherwise the capacity is positive, the buffer `Live`, `dt_sealed`. `Table`: `neT ... (RuntimeT.assertFailedUsizeUsize env)` at `dot`'s index.

## S2-D4. Cut states (`VerifyKeccakT/Inv.lean`) and parts
- `I81` (label 81), `J103` (`Entry`), `I114`, `W162`/`D191` (`Weights`, `Last`), `I214`, `J264`, `L293 k` (`Layers`), `I326` (labels 326 and 370), `K415`, `I441`, `J480`, `J488` (`Outputs`, `Inputs`), `I512`, `TB`, `T558` (`Tail*`), `FInv` (label 65). Each names the registers and frame words the rest reads; vectors whose headers move to registers as `VecOk`/`SlOk`.
- Loops: the weights' loop (`Weights.wl_loop`, `Total.loop`, measure `1600 - j`, stores into the reserved block whose room `RsPost` gives; the branch where `reserve` grows refuted by `decide`), the layers' loop (`Layers.ly_loop`, measure `depth - k`, `k` from 1, exits when `k + 1 = depth`). The other 22 back edges of `cg.json`'s count are forward jumps of the segment dispatches (to labels 191, 371, 480), not loops.
- `total` (`Total.lean`): `rv_autoT ... stop [28]` (the prologue's first `sp -= 0x7f0` and the 13 saves; label 14's `sp -= 0x200` is in `Entry`), `Ctx` from the pre, the parts chained, `BaseM` of the saves by `rv_closeT` and `TranscriptAtT.frameF`; the parts' hypotheses cleared before the closers (with them in context the closing `rv_closeT` timed out at `whnf`).

## Evidence
- `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.KeccakT7d3` (under `ulimit -v 25165824`) -> `Build completed successfully (5730 jobs).` (after the last edit of `Inv`, so every part rebuilt), no warning from the new modules.
- Axioms: `VerifyKeccakT.total` and `KeccakT7d3.verifyKeccak` pinned `[propext, Classical.choice, Quot.sound]`; `KeccakT7d2.verifyLayer` (edited for R1-1) still pinned.
- `grep -n "sorry\|admit\|native_decide\|bv_decide\|maxHeartbeats" Rv64mc/Proof/Keccak/VerifyKeccakT/*.lean Rv64mc/Table/KeccakT7d3.lean` -> nothing; lines at most 120 characters (character count); no em or en dashes.
- No existing statement changed except `KeccakT7d2.verifyLayer`'s hypothesis list (R1-1, one hypothesis removed, as the coordinator asked).

## Ledger
- Row 60 `yes`. Struck: `VerifyLayerT.PreT` at 60, `OpenT.PreT` at 60. Annotated "discharged at 60": `dot` (158/60, with `DotNe`), the transcript chain, `eq_kernel`, `sumcheck`, `concat` (87). New obligation: `VerifyKeccakT.PreT` at `walk` (42) step 540.

## Lessons (executor)
- `rv_symT` takes the first contract in `using` whose callee matches: two sealed instances of one callee with different slots in one run give the second call the first's pre. One part per such call.
- `lake build` under the 24 GB address cap sometimes fails to create a thread and exits silently; rerun (a silent `chk` is not success).
- `repeat (refine lemma ?_)` over a `setMem` chain can hit maximum recursion on the last failing unification (not caught by `repeat`): use `iterate n`.
- `rw [fk_rd ..]` without `(c := ...)` can rewrite a matching read inside the register file.

## Not done
- Nothing of the brief. No review round has run on Session 2.

## Where to look hardest
- `Calls.dt_sealed`/`TailBase.dt2_sealed` and `DotNe.neT`: the case split on the slices' length at step 578.
- `Inv.I512`/`Tail3.p558`: `ResOk`'s outputs disjunct (`[sp + 0x38]` is `-1` or the capacity of the vector at `sp + 0x148`, its pointer and length read at `0x150`, `0x158`).
- `VerifyKeccakT.PreT` at `walk` step 540: `output = [obj + 0x110] + 0x280` with 25 elements inside the vector only after the code's length check `> 0x40` (so `OwnSlice` holds there); argued from the template.

## Close-out at the merge of session 2 (by the coordinator)

Review t4s2 R1 (clean) nits: the third `dot` contract is `VerifyKeccakT.neT` in module `VerifyKeccakT/DotNe` (the ledger now says so); the `multilinear_eval::<E>` obligation now records 60's site as discharged by `ml_sealed`; of the 22 back edges that are not loops, 8 go to the segment dispatches (191, 371, 480), 11 to the epilogue at 65 and the rest to error or check-outcome blocks (404, 532, 543), none a loop; and `grinding_bits`, `base_mul`, `E::mul` and the abort callees are called directly, not through sealed contracts (README corrected).

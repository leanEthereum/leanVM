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

## Not done
- `verify_keccak` (60, 626 instructions, 24 loops): not started (budget). Its callees are now all total; its post must give what `walk` (42) needs. The obligations `VerifyLayerT.PreT` and `OpenT.PreT` at 60 are in the ledger.

# Wave T3 defence: next_scalar and grind_check, the transcript lemmas, NextScalarsC's capacity

## Proofs: `Transcript::next_scalar` and `Transcript::grind_check` (T2 functions, landed in T3)

**Theorems.** `Transcript.NextScalar.nextScalar_image` (`NextScalarC`) and `Transcript.GrindCheck.grindCheck_image` (`GrindCheckC`), each from `KeccakFData env`, `env.stackLimit.toNat % 8 = 0` and `928 ≤ need` (the frame's `48` above `duplex`'s `880`); `_image_of` forms from `duplex`'s contract; `total` on any program holding the template. All pinned to `[propext, Classical.choice, Quot.sound]`. `Post` and `Wr` in each `Defs.lean` are abbrevs that copy the frozen post and write set; the end theorems' types are the frozen contracts.

**Map.** `NextScalar.lean` and `GrindCheck.lean`'s docstrings: the entry to the cut at label 31 (`entry_ok`, `Entry.lean`), the push or `absorb_nonce` (`push_ok`, `Push.lean`), `grind_check`'s mask test and epilogue (`tail_ok`, `Tail.lean`). Every region loaded or stored has a window from `Fx`, fixed at the entry: the transcript and the slot (`DstOk`), the proof header (`ReadOk`), the stream element (`InHeapB`), the frame (`room`). No cut relies on a `KeptH`-style fact.

**Heartbeats** (measured by the reviewer, `#count_heartbeats` under `Elab.async false`; each raise about 1.5 times):

| declaration | measured | `maxHeartbeats` |
| --- | --- | --- |
| `NextScalar.entry_a` | 676,360 | 1000000 |
| `NextScalar.push0` | 487,623 | 730000 |
| `NextScalar.push1` to `push3` | 439.9k each | 660000 |
| `GrindCheck.entry_ok` | 614,936 | 920000 |
| `GrindCheck.push_ok` | 332,958 | 500000 |
| `GrindCheck.tail_ok` | 148,418 | 225000 |

`set_option hygiene false` in `NextScalar/Push.lean`: the `ns_push` macro reads the binders of `push0` to `push3` and the executor's `hM_i` names; one declaration for the four slots would exceed 1M.

**Imported legacy lemmas.** `Proof.Transcript.GrindCheck.mask_eq` (the code's mask is `powMask`), `Proof/Transcript` `Sample` and `AbsorbNonce`, `SpongeAt.push`, `SpongeAt.keep`.

**Review round 1** (the only one): sound, the frozen contracts proved unchanged. Fixed: R1 (Required) `GrindCheck/Tail.lean`'s copy of the legacy `mask_eq` and its helper `not_shl_allOnes` deleted, the legacy lemma imported; dead `fail_of` (both `Defs.lean`) deleted; docstrings (`k` for the slot, part theorem names, `Fx.bits`, `Kept`'s `s0`/`s1`). Not taken: deriving `verdict_eq`/`checked_iff` from legacy `tag3_iff`/`checked_of_byte` (the rewrite forms are what the executor's goals need), and sharing the `hwf` window block and the slot and post-`duplex` blocks between the two functions (six and four copies): a shared `Fx`-over-the-transcript-register lemma is worth it when `next_scalars` and `sample`'s callers need the same blocks, in T3.

## The transcript lemmas (`Shared/Lemmas/Transcript.lean`, `72ae904025`)

The R1-6 set as announced, `next_scalar`'s representation lemmas moved there (`Agree`, the `agree` lemmas, `TranscriptAtH.update`), and three helpers (`Agree.of_frame`, `DstOk.of_sp_le`, `ReadOk.of_sp_le`). Departures from the announcement: `TranscSlotPre.next` re-establishes the precondition for a new slot (`slot'`, `n'`), since each call of a chain has its own result slot; `VecAtH.keep` and `SliceEAt.keep` state the header's words missing `W` word by word (as `PVecAtH.keep`), which needs no no-wrap fact. `trKeepT` and `trSpongeT` state K2's `TrKeepT` and `TrSpongeT` verbatim. The same commit names `VecAtH`'s header offsets `GenF.Layouts.Vec.cap/ptr/len` (they resolved to the legacy `Rv64mc.Layouts.Vec`, equal values); the whole library builds.

## Frozen statement changed: `NextScalarsC` pins the returned `Vec`'s capacity (WFcommon rule "a function that may grow a buffer pins its capacity")

B's `TableSumcheck` grows the evaluations vector `next_scalars` returns, and charges its regrowth from the capacity it starts with; the post said only `cap ≥ len` (inside `EVecAtH`).

**Before** (the `some` branch of the post):

```lean
| some (vs, t') => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
    ResultVecEAt m' (regs .x10) (some (vs.map Model.limbs)) bufs ∧ TranscriptAtH env m' (regs .x11) t' bs ∧
    proofAddr m' (regs .x11) = proofAddr m (regs .x11)
```

**After**, with the new definition:

```lean
def collectCap (n : Nat) : Nat := ((collectCaps n).getLast?).getD 0

| some (vs, t') => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
    ResultVecEAt m' (regs .x10) (some (vs.map Model.limbs)) bufs ∧
    m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) =
      BitVec.ofNat 64 (collectCap (regs .x12).toNat) ∧
    TranscriptAtH env m' (regs .x11) t' bs ∧ proofAddr m' (regs .x11) = proofAddr m (regs .x11)
```

**Why this value.** `(0..count).map(next_scalar).collect::<Result<Vec<E>, _>>()` goes through `GenericShunt`, whose lower size hint is `0`: the first element allocates `RawVec`'s minimum non-zero capacity for a 16-byte element, `4`, and each push past the capacity doubles it; no element, no allocation (capacity `0`). So the capacity after `count` scalars is the last of `collectCaps count` (the list `collectP` already sums, `4 * 2^j` up to the first at least `count`), and `0` for `count = 0`. Where the Model is `some`, all `count` scalars were read, so `count` is the length.

**Python coverage.** `contracts/t2.py`'s `NextScalarsC.post` checks the new conjunct after the header (`cap != collect_cap(len)` is a failure, `'Vec capacity'`); `collect_cap` mirrors `collectCap`. `wt2.py peak` now also checks the capacity of every `next_scalars` return on constructed states (counts 1 to 39, every growth step).

**Evidence.**
* `wt2.py peak 600 739` (`run_wt2_peak_cap_741.log`): 0 failures, 289 `next_scalars` returns checked.
* Negative control, the mutation `scalars-cap-len` (the reference expects the length instead of the growth's capacity), `wt2.py peak 300 841 1` (`run_wt2_peak_cap_mut_841.log`): 137 capacity failures, the observed capacities `4`, `16`, `32`, `64` at counts `1` to `3`, `10` to `15`, `17` to `31`, `33` to `36`; the returns it passed are the counts equal to a capacity.
* Capture on every fixture (36 words files, honest, flip, trunc, `--flips 1`), `run_capture_t2_cap_791.log`: 6685 `NextScalarsC` calls, 0 failures, `Pre` held on all.
* Capture negative control, `--mutate scalars-cap-len` on `chain4-rate1` and `fibonacci-rate4` (`run_capture_mutation_t2_cap_824.log`): 540 of 702 calls fail with `Vec capacity` (the callers' counts `1`, `2`, `3` and the like, below their capacity `4`).

The statement change is the post's only change: `Pre`, the write set, `P`, `D` and the stop are as frozen. No proof uses `NextScalarsC` yet; the library builds (6243 jobs, rc 0).

## Wave T5: `ring_switch`'s contract and cut predicates, frozen and fuzzed (not proved)

**Statements.** `RingSwitchC` in `Rv64mcFaithful/ProofF/Shared/Contracts/RingSwitch.lean` (with `ringSwitchP`, `ringSwitchD`, `RingSwitchPre`, `RingSwitchPost`, `RingSwitchOut`); its `Ok` post states the `RingWeight` through T3's `RingWeightAtH` (`Shared/Contracts/VecRuntime.lean`), so `walk`'s `drop<RingWeight>` chains on the same predicate. `Frobenius8C` is T3's (`VecRuntime.lean`, `2c4ca03d4b`); this wave defines none. The map is `Rv64mcFaithful/ProofF/RingSwitch2/Defs.lean`'s docstring (frame, regions, cuts, 27 parts), with the Model's partial values (`coefAcc`, `frobRow`, `psiAcc`, `tgtAcc`, `pieces`); the cut predicates are `RingSwitch2/Cuts.lean`. Definitions only, no proofs, no `sorry`; `lake build Rv64mcFaithful.ProofF.RingSwitch2.Cuts` rc 0 (4467 jobs). The pilot's `ProofF/RingSwitch/` is untouched.

**Contract, each conjunct and its Python check** (`contracts/t3rs.py`, `RingSwitchC`):
* `own = bp`, `bp.Nodup`, `bp` in use, `bp` not a proof block and apart from the slot and the transcript: `pre` (`the point block not in use`, `a proof block`, `meets the slot or the transcript`); capture's heap check that every freed entry block is owned.
* `TranscSlotPre` (64-byte slot): `pre` through `t2b.heap_pre`.
* the header: `EVecAtH`, 8-aligned, `ReadOk`, `OffFree`, apart from the slot and the transcript: `pre` (`the header ...`, `EVecAtH: the point`).
* `a3 = |s|`, `InputOk`, alignment of a nonempty `s`, `EListAtH`: `pre` (`InputOk s`, `s unaligned`); `s` is read at the call as `x13` elements.
* post `some`: the tag word not the niche, the target's limbs, `RingWeightAtH` (the point's `Vec` the entry's header and elements owning `bp`, the coefficients' `(64, kb, 64)` and the Model's 64 elements owning the new block), the live set (capture: the returned blocks exactly `bufs`, nothing owned freed), the transcript at the Model's state, the proof pointer kept: `post`.
* post `none`: the niche, `bp` freed (capture's heap check, `post`), no panic (the reference's `kind` is `err`, not `panic`).
* `RingSwitchOut`, `HeapW`: capture's frame check (`out`); `ringSwitchP |s|`: capture's peak check; `ringSwitchD`: capture's drift check; the exact stop: `stop` (`stop_exact`, the failure the reference's panic).

**Cuts, each conjunct and its Python check** (`CUTS` in `contracts/t3rs.py`, registered through `contracts/t.py`'s `CUTS` and one `CUTS.update(t.CUTS)` line in `capture.py`). Every cut checks `Fr` (`sp`, the 13 saved registers, the two static words `0xa0000348`, `0xa00003e0`; `FrameW` is capture's continuous frame check; the entry `Pre` is the contract's), `Inp` (header bytes, the point's and `s`'s elements), `Hp` (the entry blocks in use with their sizes, the call's blocks exactly the cut's, each `Fresh`: size `alignSize n`, 8-aligned, in the heap, apart from the slot, the transcript and the `Proof`; the top at most `tau + delta`), and its own registers and slots below. A cut's indices are its visit count in the call, so the visit order is checked too.
* `rs-grind`, `GrindAt` (23): `Args`, no new block, top at most `tau`; `Ok`: `x10` the unit's tag and the transcript at the grind's state; `Err`: another `x10`.
* `rs-samp1` .. `rs-samp15`, `SampAt k` (`sampLabel k`): `Args`, `x9`, `x19`, `x26 = cb` fresh, samples `0 .. k` in `cb`, the transcript after `k` samples, `x8 = cb + 0x80` from `k = 9`.
* `rs-coef`, `CoefAt p` (412): `Masks`, `Co` (`Ch 16`, `Fx`, `kb`, `pw` fresh and distinct, the top at most `tau + ringSwitchP`, `kb` ends by `tau + ringSwitchD`, `0x1f8 = 64`, `0x30 = pw + 8`), `x26`, `x12 = 16 p`, `x30 = 8 p`, `x6`, `x13`, `0x208 = 8 p`, `kb` and `pw` the Model's `coefAcc p`.
* `rs-mul`, `rs-mulend`, `MulAt`/`MulEnd p b` (588, 1203): `Row` (`0x50`, `0x58`, `f_p`'s 24 pieces at `0x68 .. 0x120`, `pw`, `kb`'s first `8 p + b` elements), the cursors (`x10 = -b`, `x11`, `x12`; at 1203 the product's limbs in `x11`, `x10`, the cursor at `0x168 .. 0x178`, `x7 = -8`), `x30 = 0xff00`.
* `rs-sq`, `SqAt p j i` (1226): `0x58`, `0x208 = 8 (p + 1)`, `kb` after `p + 1` rows, `pw` after `j` Frobenius updates (`frobRow`), the value after `i` squarings in `x14`, `x13`, `x12 = 8 - i`, `x10`, `x11`, `x29`, `x28`, `x30`, `x26`, `x7`, `x20`.
* `rs-coefdone`, `CoefDone` (1343): `0x208 = 64`, `kb`, `pw` after eight rows, `x11 = pw`, `x26 = cb`, `x20`.
* `rs-psi`, `rs-psiend`, `PsiAt`/`PsiEnd i b` (1416, 2321): `PMasks`, `Im` (`Ch 16`, `Fx`, `kb` fresh with the 64 coefficients, the copy at `0x1b0 .. 0x1c0`, `0xd0 = 16 |s|`, the images' block fresh and at `0xf0` for a nonempty `s`, the call's blocks `[cb, kb]` and the images', top at most `tau + ringSwitchP`), `Img` (`i < |s|`, `0xd8`, `0xe0`, `0xe8`, `0xf8`, the images before `i`), `x10`, at 2321 `x6`, `(psi, power)` in `(x21, x17)`, `(x11, x12)`.
* `rs-tgt`, `rs-tgtdone`, `TgtAt q`/`TgtDone` (2339, 2420): `Im`, `Tgt` (every image; for an empty `s` the dangling `8` at `0xf0`), `x21 = 7 - q`, `x23`, `(target, z)` in `(x18, x19)`, `(x24, x25)`; at 2420 the target.

**Commands and last lines.**
* `capture.py --mode contracts --contracts rs --cut rs-grind ... --cut rs-samp15 --flips 1 --seed 935 --jobs 8` on the 36 words files (`run_capture_t3rs_935.log`): `summary: contracts rs, 72 runs, 13 calls checked, 0 failures (Pre 0, other 0), 0 shadow/ABI errors, 0 cut failures, ...`; every cut held at every visit (13 each of `rs-grind`, `rs-samp1` .. `rs-samp15`, `rs-coefdone`, `rs-tgtdone`; 104 `rs-coef`, `rs-tgt`; 832 `rs-mul`, `rs-mulend`; 6656 `rs-sq`, `rs-psi`, `rs-psiend`). The fixtures have one call site (`walk`), always `Ok`, `|point| = 15`, `|s| = 64`.
* `run_wt3_ringswitch.sh` (`wt3_ringswitch.py`): `rand` 4 x 600 (seeds 936 to 939), `room` 400 (940), and `rand` 300 with `MUT=1` (941). Honest runs, 0 failures: 2,489 cases where the `Pre` holds, each checked against the reference (`rand`: 1,216 `Ok` returns, 635 `Err` returns, 291 panic stops, about 600 states excluded by the `Pre`, tabulated by the conjunct that fails; `room`: 219 `Ok` returns, 128 stops without `Room`). With `MUT=1`, 268 failures (`target`, `GrindAt: mutated`, `stop with Room panic`).
* Negative controls on capture (`run_capture_t3rs_mut_942.log`, three fixtures): `rs-pre-cap` caught (`Pre` fails, rc 1), `rs-post-target` caught (1 post failure, rc 1), `rs-cut-psi` caught (`rs-psi` fails at every visit, rc 1); `rs-grind-err` and `rs-stop-nofail` not reachable on the fixtures (no `Err`, no panic, no stop), caught by the unit driver (`run_wt3rs_mut_941.log`: `GrindAt: mutated`, `stop with Room panic`, and `target` from `rs-post-target`).

**Paths only the unit driver covers**: the `Err` path (stream exhausted, or a checked nonce failing; the point's block freed, the hole list compared); `absorb`'s panic (a waiting ground, the stop `a0 = 2`); the unchecked transcript; a checked nonce ground to pass; an empty point (capacity zero) and an empty `s` (the dangling pointer); the slot and the transcript on the stack or inside a heap block in use, adjacent to the header, `s`, the transcript or the `Proof` (and overlapping them, where the `Pre` fails, tabulated `excluded ...`); a full heap (the stop exactly without `Room`). The driver also checks `GrindAt`'s `x10` at label 23. Two driver bugs were found and fixed before the final runs (the `Proof` laid over `s` or the header, both read only and allowed by the `Pre`, overwrote what the reference had read); neither was a statement's fault.

**Not covered**: the other cuts on the `Err`, panic and stop paths are not reached by capture (the parts B and the stops of C, F, K are checked only through the contract on unit states); `PsiAt`'s images prefix is compared at `i < 3` and every 37th image (all images at `TgtAt`); `Fr`'s `Static` is checked on the two words the code reads, not the whole static data; the peak (`ringSwitchP`) only on the fixtures (capture), the unit driver checks the drift and the stop's `Room`. The intra-kernel chunk predicates of parts H1 to H5 and L1 to L7 are not frozen (wave K2's precedent: the parts' own lemmas).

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

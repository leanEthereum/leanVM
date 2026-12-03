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

# Defence: wave 8, track B1c (MainSpecB: transcript and Merkle), batch 2

- Worktree `/home/devops/leanEthereum/leanVM-t8`, branch `formal/rv64mc-boolb-b1c2`.
- Base `4861555ab`. Head `e1aab8b56`.
- Commits (oldest first):
  - `f8d36540b` feat(formal): rv64mc's next_scalar and grind_check ask the stream Placed only for within
  - `1b63ba376` feat(formal): rv64mc's next_scalars and its iterator with no abort under a heap budget
  - `c67a55ec7` feat(formal): rv64mc's Transcript::merkle with no abort under a heap budget
  - `1a8d63e64` docs(formal): rv64mc's B1c batch 2 no-abort rows and README
  - `91f50d553` feat(formal): rv64mc's next_scalars shunt of verify_gkr_grand_products with no abort under a heap budget
  - `8d71de55f` chore(formal): rv64mc's NextScalarsB heartbeat options with their reasons
  - `e1aab8b56` chore(formal): rv64mc's HashLeafB at 600000 heartbeats

Paths are relative to `formal/rv64mc/`.

## Summary

Second contracts with no stopping set (B0's recipe), each proved from the total proof's skeleton, each with a `Table` theorem (`Table/BoolB1c3.lean`) over every `env` whose open facts do not read the heap's end, and its `within` corollary:

| # | function | proof | budget (`Fits`) | `Table` theorems |
| --- | --- | --- | --- | --- |
| 212 | `GenericShunt::next` of `next_scalars` | `Proof/Transcript/ScalarsIterB.total`, `totalP` | 0 | `BoolB1c3.scalarsIterB`, `scalarsIterW` |
| 44 | `Transcript::next_scalars` | `Proof/Transcript/NextScalarsB.total` | `nsBudget = 71 + (48 count + 151) count` | `BoolB1c3.nextScalarsB`, `nextScalarsW` |
| 226 | `memcmp` (`within` only) | `Proof/Runtime/MemcmpB.totalP` | 0 | `BoolB1c3.memcmpW` |
| 78 | `Transcript::merkle` | `Proof/Transcript/MerkleB.total`, `totalP` | `merkleBudget = q (32 w + 32) + 16 q + 7` | `BoolB1c3.merkleB`, `merkleW` |
| 171 | `GenericShunt::next` of `verify_gkr_grand_products`' `next_scalars` closure | `Proof/Bus/ShuntScalarsB.total` | `shuntBudget`, `nsBudget` at `1 << size` | `BoolB1c3.shuntScalarsB`, `shuntScalarsW` |

Review R1 nits folded in: R1-2 (`StreamPlaced` moved to a `PreBP` in `NextScalarB` and `GrindCheckB`, D1), R1-4 (`HashLeafB` at 600000), R1-5 (counts below, D3). Not done: `sumcheck_round_poly` 107 and `sumcheck` 85 (below).

## Decisions

### D1. `StreamPlaced` only in `PreBP` (R1-2), and `StreamPlaced.frame`

- **What.** `NextScalarB.PreB` and `GrindCheckB.PreB` lose `StreamPlaced`; each module gains `PreBP := PreB ∧ StreamPlaced`, `totalP` (by `TContract.mono`) and `preBP_lower` (replacing `preB_lower`). `BoolB1c.nextScalarW`/`grindCheckW` take `PreBP` (`HoldsT.within` over `totalP`); `nextScalarB`/`grindCheckB` keep their statements over the weaker `PreB`. `TranscriptOkB.StreamPlaced.frame`: `StreamPlaced` across a frame whose writes miss the proof's address and the stream's two words, the transcript owned with its proof (the words kept, `NEXT` no lower).
- **Why.** The B proofs never read it (the old `total` threw it away); only the lowering does. This is a change to batch 1's merged contracts, as the brief asks; no other module used `NextScalarB.PreB` or `GrindCheckB.PreB` (`grep -rn "NextScalarB\.\|GrindCheckB\." Rv64mc`: only `Table/BoolB1c.lean`).
- **Claims.** `PreB` is weaker than before, so every former caller still discharges it.
- **Evidence.** `lake build Rv64mc.Table.BoolB1c` passes (in the final build below).

### D2. The iterator (212, `ScalarsIterB`)

- **What.** `PreB = ScalarsIterT.PreT ∧ Ground m T false` (`T` the shunt's transcript word), `PostB = PostT ∧ Ground m' T false`, `PreBP` adds `StreamPlaced`. Invariants `TailInvB`, `MidInvB`, `NoneInvB` add the tag `0`; `next_scalar` through `NextScalarB.specB` restated with `Ground` unfolded (batch 1's D2). The tag through the prologue's stores by `TranscriptOkB.getMem_setMem_frame (k := 48)` and through the start's store by `apart_ne` (shunt apart from the transcript); through the slot's and residual's stores by the `Apart` facts of `Ctx`.
- **Claims.** `preBP_lower`: the shunt, slot and residual owned, so `Placed` (`OwnSliceB.placed_of_owned`); the transcript by `TranscriptAtT.lower` with `StreamPlaced`.
- **maxHeartbeats.** `tail` keeps `ScalarsIterT.tail`'s `1000000` (copy without it: `timeout at whnf` at line 66 at 200000).
- **Evidence.** `campaign/scripts/lean-check.sh Rv64mc/Proof/Transcript/ScalarsIterB.lean` -> `time 25.69 s, peak 4924040 KB`, no message.

### D3. `next_scalars` (44, `NextScalarsB`) and its quadratic budget

- **What.** `PreB = NextScalarsT.PreT ∧ Ground false ∧ StreamPlaced ∧ Fits nsBudget`, `PostB = PostT ∧ Ground false`. The iterator is taken in its `within` form (`IterW`: `PreBP` to `PostB` and `NEXT' ≤ NEXT + 0`), `alloc` as `BoolB1a.allocW`, `reserve` as `ReserveSpecBW` (`BoolB1a.reserveEW`). Invariants: `CallInvB` (tag, `NEXT ≤ NEXT₀`), `LInvB k` (tag, `len + k = count`, `NEXT ≤ NEXT₀ + nsAt len`), `SInvB k` (tag, `len + k + 1 = count`, `NEXT ≤ NEXT₀ + nsAt (len + 1)`), `FinInvB` (tag). `nsAt L = 71 + (48 L + 151) (L - 1)`; lemmas `nsAt_one`, `nsAt_mono`, `nsAt_step` (`nsAt L + (48 L + 151) ≤ nsAt (L + 1)`, `L ≥ 1`), `nsAt_le` (`L + 1 ≤ c → nsAt (L + 1) ≤ 71 + (48 c + 151) c`), `le_nsBudget` (`count ≤ nsBudget`, for the `reserve` bytes bound).
- **Why quadratic.** `reserve(1)` is called at a full vector (`len = cap = L`), charging `(2L + L + 1 + 8) 16 + 7 = 48 L + 151` (`ReserveB.reserveBudget`); `ReservePostB` bounds the new capacity only from above, so the stated contracts allow a `reserve` at every push. The brief accepts it; the counts at the five call sites are small (`sites2.py nextScalars`: `VerifyBusBalance` 122 `count = 2`, `VerifyLayer` 23 `47`, `VerifyKeccak` 508 `64`, `TableSumcheck` 274 a table's width, the shunt 171 `1 << size`; the review's list adds WHIR's `(1 << mu) + fold_count`, `mu ≤ 5`, through `sumcheck_round_poly`).
- **The stream at each iterator call.** Not carried: `sp_frame` derives `StreamPlaced env M T` from the entry's and `BaseM`'s frame from the entry (`NextScalar.Out` misses the proof's words, `NextScalarT.out_miss`), through `StreamPlaced.frame` (D1). So R1-2's remark holds: the iterator's caller can show it at every call.
- **The tag** through `alloc` (`keep1_2`, the transcript owned), `reserve` (its frame, `GrowOut` the header, `growOut_hdr`), the element's stores (fresh, `≥ NEXT₀`) and the frame's stores (owned transcript below `NEXT₀` or above the stack top).
- **`alloc`'s null** (`handle_error`): refuted, `AllocPost` puts the block at or above `NEXT ≥ 0x10000000` (`hW.next_ge`).
- **maxHeartbeats.** `loop` `1000000` (600000: `timeout at whnf` at line 471); `first_ok` `400000` (200000: `timeout at isDefEq` at line 616). Reasons beside each option; measurements in commit `8d71de55f`.
- **Evidence.** `lean-check.sh Rv64mc/Proof/Transcript/NextScalarsB.lean` -> about `50 s, peak 5.8 GB`, no message.

### D4. `memcmp`'s `within` corollary (`MemcmpB`)

- **What.** `PreBP = CmpPreT ∧ (len = 0 ∨ both buffers Placed)`; `totalP`, `preBP_lower`; `BoolB1c3.memcmpW` (budget 0) over `RuntimeT.memcmp`.
- **Why.** `merkle`'s roots' loop needs `NEXT` bounded after each `memcmp` (the next `root`'s `Fits`), and `MemcmpSpecT`'s frame does not bound `NEXT` above (`Env.MayWrite` includes `nextAddr`).

### D5. `merkle` (78, `MerkleB`)

- **What.** `PreB = MerkleT.PreT ∧ Placed root 32 ∧ Fits merkleBudget`, post `MerkleT.PostT`. `PreBP` adds `StreamPlaced` and the queries `Placed` (both read by `InWin` in `PreT`). Re-proved parts: `loop1` (`L1InvB`: `L1Inv`, `Shaped` of the paths checked, `NEXT ≤ NEXT₀`; its continuation receives `Shaped m o w n` and `x15 = n` from the lengths' check), `loop2` (`L2InvB`: `NEXT ≤ NEXT₀`), `mid_ok`, `loop3` (`L3InvB`: `NEXT ≤ NEXT₀ + (n - k) · pathCharge`, `pathCharge = 32 w + 32`; `root` through `BoolB1c2.rootW`, its `Fits` because `rootBudget` reads the path's leaf length, `w` by `Shaped` through `keepLow`; `memcmp` through `memcmpW`, the digest `Placed.of_stack`, the root `Placed` by the pre and `NEXT` growing), `coll_ok` (`DInvB`; `alloc` through `allocW`, `Fits` of `16 n + 7` with `n = x15`; the capacity's failure refuted by `cap_pass` from `56 n < 2^64`; `alloc`'s null as D3). `MerkleT`'s `loop4`, `fin_ok`, `err_ok` reused unchanged (no call that can abort).
- **Why `Shaped`.** The T proof checks every leaf's length against `leaf_words` (`loop1`) but did not record it; `root`'s charge is over the leaf's own length, so the budget in `w` needs it.
- **Claims.** The budget covers the use: per path `rootBudget = 32 w + 32`, `q` paths (`x15 = n` after the lengths' check), then `16 q + 7` for the leaves' vector.
- **Evidence.** `lean-check.sh Rv64mc/Proof/Transcript/MerkleB.lean` -> `time 11.64 s, peak 4176432 KB`, no message; no heartbeat option.

### D6. The bus shunt (171, `ShuntScalarsB`)

- **What.** `shuntCount = 1#64 <<< (size &&& 63).toNat` (the code's `sll`, the size word `m.getMem (m.getMem (a1 + 8))`), `shuntBudget = 71 + (48 c + 151) c` at `c = shuntCount`. `PreB = PreT ∧ Ground false ∧ StreamPlaced ∧ Owned size 8 ∧ Fits shuntBudget`, `PostB = PostT ∧ Ground false`. `sealed` adds the count to `CallPre` and asks the tag, the stream and `Fits` at the call's memory. `BInvB`/`CInvB` carry the tag, the stream (`sp_of_get`), `NEXT ≤ NEXT₀` and the size word kept (so `x12 = shuntCount` at the call, after `rv_symT`'s `1#64 <<< (M.getMem sizeptr &&& 63#64).toNat`); `TInvB`, `FInvB` the tag. `entry_ok` derives all four from its `hK` (the entry's words kept outside the saved slots; `NEXT` by `hK` at `nextAddr`).
- **Why the size word owned.** The size is loaded before the start's store, but only `hK` (outside the frame's slots) carries it to the load; `Owned` places it outside them. At the one site the closure captures a local of `verify_gkr_grand_products` (its frame, `Owned`).
- **Claims.** `PreB` lowers as it stands (`preB_lower`): every object owned, the stream `Placed`.
- **Evidence.** `lean-check.sh Rv64mc/Proof/Bus/ShuntScalarsB.lean` -> `time 14.70 s, peak 4076828 KB`, no message.

### D7. `Table` theorems (`BoolB1c3`)

- Every `...B` is its proof at the image over `HashT.KeccakTables env` (and `hnext` where it allocates; `merkleB` also `log2_strict`'s tables, `hdat`, as `TranscriptT5b.merkle`), callees `BoolB1c.nextScalarB`, `BoolB1c2.rootW`, `memcmpW`, `BoolB1a.allocW`, `BoolB1a.reserveEW`, `RuntimeT.handleError`, `RuntimeT.memcmp`. No `hend`. Every `...W` is `HoldsT.within`. `#guard_msgs` pins `[propext, Classical.choice, Quot.sound]` on all 9 and on each `total`.

## Call sites: which fact discharges each new `Pre` conjunct, and who uses each `Post`

(`python3 campaign/scripts/sites2.py <name>`; owed by the callers' second contracts unless said otherwise.)

- **212** (`next_scalars`' loop, one site, link field `«next»`): discharged inside `NextScalarsB` (`IterW`): `PreT` as the T proof, the tag by `LInvB`/`CallInvB`, the stream by `sp_frame`. Post tag used by `NextScalarsB`'s invariants; `NEXT' ≤ NEXT` by its heap bound.
- **44** (`sites2.py nextScalars`: shunt 171 at 34, `TableSumcheck` 274, `VerifyBusBalance` 122, `VerifyKeccak` 508, `VerifyLayer` 23; and `sumcheck_round_poly`): tag `none` (the protocol, as `next_scalar`'s), the stream (decoded before the verifier), `Fits nsBudget` (the caller's heap accounting over the constant counts above). 171's discharged inside `ShuntScalarsB`. Post tag for the caller's next read; heap use `nsBudget`.
- **78** (`sites2.py merkle`: `VerifyStackedOpening` closure 351 and 710): the root `Placed` (`x12` loaded from `sp + 0xb8`: a commitment digest of the decoded proof, below `NEXT`, or of the caller's frame); `Fits merkleBudget` (`q` the WHIR query count, `w` the leaf's words); for `merkleW` also the stream and the queries `Placed` (the queries vector built by `sample_queries`, below `NEXT`). Post unchanged; heap use `merkleBudget`.
- **226** (`memcmpW`): asked only by `MerkleB.loop3` (site 91), discharged there.
- **171** (`verify_gkr_grand_products`, link `genericShuntMapRangeUsizH358d5da0_AsIterator_Next`): tag `none` (its loop reads the transcript after a grind and a sample), the stream, the size word owned (a local of its frame), `Fits` of `next_scalars`' budget at `1 << size` (`size` a layer's size, small). Post tag for the next layer's reads.

## Evidence

- `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.BoolB1c3 Rv64mc.Table.BoolB1c Rv64mc.Table.BoolB1c2 Rv64mc.Proof.Transcript.ScalarsIterB Rv64mc.Proof.Transcript.NextScalarsB Rv64mc.Proof.Transcript.MerkleB Rv64mc.Proof.Bus.ShuntScalarsB Rv64mc.Proof.Runtime.MemcmpB Rv64mc.Proof.Transcript.NextScalarB Rv64mc.Proof.Transcript.GrindCheckB Rv64mc.Proof.Transcript.TranscriptOkB` -> `Build completed successfully (5494 jobs).`; the log grepped for `warning|error` outside the pre-existing `Proof/Field/Reverse.lean` note: empty. After R1-4, `lake build Rv64mc.Table.BoolB1c3 Rv64mc.Table.BoolB1c2` again passes.
- `grep -nE "sorry|admit|native_decide|bv_decide|implemented_by|^axiom|maxHeartbeats"` over the changed `.lean` files: only `NextScalarsB.lean:288` (1000000), `:496` (400000), `ScalarsIterB.lean:66` (1000000), and `HashLeafB.lean:101` (now 600000). No line over 120 characters (Python `len`), no em- or en-dash.
- `git status` clean.

## Not done

- **`sumcheck_round_poly` 107** (not started). Obstacle: its callee `<[Vec<E>] as Concat<E>>::concat` (110, `ConcatVecET`, called twice) has no no-abort contract: track B1a's batch 2 left it (`defences/runW8b1a2.md`, Not done: the cut invariants carry no heap accounting, each `spec_extend`'s `Fits` needs `NEXT` bounded since the entry, its `seBudget` the capacity after the first extend, `SpecExtendB`'s `CapB`; their estimate `144 n + 544`). Every other callee has one: `next_scalars` (this batch), `next_scalar`, `grind_check` (batch 1), `alloc` (`allocW`), `E::mul`, `E::sum` of a copied iterator and `grinding_bits` (no stop already). With concat's contract, the proof is `SumcheckRoundPolyT`'s parts with the tag (needed by `grind_check`'s `GrindCheckB.PreB`), `next_scalars`' budget at `count - 2` or `count - 1`, the `vec![..]` block and concat's budget; the pre adds `count ≥ 2` (the `count - 2`/`count - 1` underflow) and, if a caller needs the tag after it, `count - 1 + eq ≤ 8` (zero grind bits): `sumcheck` samples right after, which takes any ground state, so its only caller does not.
- **`sumcheck` 85** (not started): waits on 107.

## Where to look hardest

1. `NextScalarsB`'s heap invariant: `LInvB`'s `len + k = count` (from `ScalarsIterT.Advanced`'s start advance, `hst`) and `nsAt_step`/`nsAt_le` at the `reserve` (the full vector, `cap = len = L`, so the charge is `48 L + 151`); and `IterW`'s precondition at each call (the tag rewritten through the shunt's transcript word, `sp_frame`).
2. `MerkleB.loop1`'s `Shaped` step (the branch hypothesis `hc_1` read in `M`, moved to the entry's memory by `keepLow`) and `loop3`'s `Fits` for `root` (`rootBudget` reads `M.getMem (path + 16)`, rewritten to `w` by `hlw`).
3. `MerkleB.PreB`'s root `Placed` and `PreBP`'s queries `Placed`: that both hold at the two `VerifyStackedOpening` sites.
4. `ShuntScalarsB.shuntCount` against the code's shift (`sll` by the low six bits, template step 30) and the size word `Owned` at the site.
5. The heartbeat options (D2, D3).

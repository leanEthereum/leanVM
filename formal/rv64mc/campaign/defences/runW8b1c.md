# Defence: wave 8, track B1c (MainSpecB: transcript and Merkle), batch 1

- Worktree `/home/devops/leanEthereum/leanVM-t8`, branch `formal/rv64mc-boolb-b1c`.
- Base `4542d129d`. Head `ad4b62ef6`.
- Commits (oldest first):
  - `92106611b` feat(formal): rv64mc's transcript ground state and the sponge's no-abort contracts
  - `f169535f7` feat(formal): rv64mc's Transcript::samples with no abort under a heap budget
  - `2bb0b70fa` feat(formal): rv64mc's hash_leaf and MerklePath::root with no abort under a heap budget
  - `ad4b62ef6` docs(formal): rv64mc's B1c no-abort rows, README, the ground state's obligations

Paths are relative to `formal/rv64mc/`.

## Summary

Second contracts with no stopping set (B0's recipe), each proved by copying the total proof, each with a `Table` theorem over every `env` whose open facts do not read the heap's end, and its `within` corollary (heap use):

| # | function | proof | budget (`Fits`) | `Table` theorems |
| --- | --- | --- | --- | --- |
| 113 | `Sponge::duplex` | `Proof/Transcript/DuplexB.total` | 0 | `BoolB1c.duplexB`, `duplexW` |
| 112 | `Sponge::absorb` | `Proof/Transcript/AbsorbB.total` | 0 | `BoolB1c.absorbB`, `absorbW` |
| 52 | `Sponge::sample` | `Proof/Transcript/SampleB.total` | 0 | `BoolB1c.sampleB`, `sampleW` |
| 149 | `Sponge::absorb_nonce` | `Proof/Transcript/AbsorbNonceB.total` | 0 | `BoolB1c.absorbNonceB`, `absorbNonceW` |
| 109 | `Transcript::next_scalar` | `Proof/Transcript/NextScalarB.total` | 0 | `BoolB1c.nextScalarB`, `nextScalarW` |
| 51 | `Transcript::grind_check` | `Proof/Transcript/GrindCheckB.total` | 0 | `BoolB1c.grindCheckB`, `grindCheckW` |
| 132 | `Transcript::samples` | `Proof/Transcript/SamplesB.total` | `samplesBudget = 64 count + 160` | `BoolB1c.samplesB`, `samplesW` |
| 120 | `hash_leaf` | `Proof/Merkle/HashLeafB.total`, `totalP` | `hlBudget = 32 n + 32` | `BoolB1c2.hashLeafB`, `hashLeafW` |
| 119 | `MerklePath::root` | `Proof/Merkle/RootB.total`, `totalP` | `rootBudget` (`hash_leaf`'s over the leaf's length) | `BoolB1c2.rootB`, `rootW` |

Vocabulary: `Proof/Transcript/TranscriptOkB` (`Ground`, `TranscriptOk`, `StreamPlaced`, `SpongeAt.ground_isSome`, `SpongeT.lower`, `TranscriptAtT.lower`, `getMem_setMem_frame`, `owned_lt`, `nextKeep`).

Not done: `next_scalars` 44, `sumcheck_round_poly` 107, `merkle` 78, `sumcheck` 85 (below).

## Decisions

### D1. The ground state, `TranscriptOkB`

- **What.** `Ground m a : Bool → Prop` by cases: `false` is `m.getMem a = 0#64` (`None`'s tag), `true` is `= 1#64` (`Some`'s). `TranscriptOk env m a g := TranscriptAtT env m a ∧ Ground m a g`. `SpongeAt.ground_isSome`: a sponge `SpongeAt m a r` (the partial campaign's representation of the Model's `SpongeRust`) has `Ground m a r.ground.isSome`, so the predicate is the Model's `ground` read through the layout (`Layouts.Sponge.ground = 0`, `OptionE.tagOffset = 0`, tags `0`/`1`). The module's docstring states the protocol's rule: a grind of nonzero bits leaves `some`, the next sample takes it, every other step keeps it.
- **Why.** `Sponge::absorb`'s `assert!(self.ground.is_none())` is the only abort of the sponge layer a precondition must rule out; every other abort is refuted by `SpongeT` (the count) or by `duplex`'s new post (count `0`). A `Bool` index lets each contract say where it leaves the state (`absorb`, `next_scalar`: `false` kept; `sample`: `false`; `absorb_nonce`: `true`; `grind_check`: `false` kept on zero bits; `samples`: `false` when `count ≠ 0`). Defined by cases, not with `if`, so that `Ground m a false` reduces to `m.getMem a = 0#64` by `whnf`.
- **Claims.** (a) `TranscriptOk` is defined once and used by no other definition than the contracts' pre/posts (they state `TranscriptAtT`/`SpongeT` and `Ground` as separate conjuncts so that the total proofs' hypothesis numbering stays). (b) `SpongeAt.ground_isSome` builds with no `sorry`.
- **Evidence.** `campaign/scripts/lean-check.sh Rv64mc/Proof/Transcript/TranscriptOkB.lean` -> no output, 2.5 s.

### D2. `rv_autoT` does not see through `Ground`: prove under `show` with the conjunct unfolded

- **What.** Each contract is stated with `Ground` (`AbsorbB.PreB`, `PostB`, ...); its proof starts `show HoldsT env p i need (fun regs m => PreT env regs m ∧ m.getMem (regs .x10) = 0#64) (fun ... => ... ∧ m'.getMem (regs .x10) = 0#64) Out` and passes callees restated the same way (`have hab' : HoldsT ... := hab`).
- **Why.** With `Ground` in the post, `rv_symT`'s closer left the whole `Holds.post` goal (it does not unfold the definition), measured on `AbsorbB.tail_ok`. The restated forms are definitionally equal, so `show`/`have` check by `rfl`.
- **Claims.** No contract is weakened: `specB` is stated with `Ground` and is what the `Table` theorems give. Recorded in `notes/total-correctness.md`.

### D3. `duplex` (`DuplexB`)

- **What.** `PostB`: `SpongeT`, `n_pending` (at `320`) `= 0`, the tag word kept. `mid_ok`'s `slice_index_fail` path (count `≥ 5`) is refuted from the count at the entry (`SpongeT`), carried to the cut's memory by `getMem_owned_out` (the frame writes only the stack). `preT_lower` by `SpongeT.lower` (owned, so `Placed`).
- **Why.** `absorb`'s bounds check after a full queue's permutation reads the count `duplex` leaves; the T contract only said `≤ 4`. Every caller (`absorb`, `absorb_nonce`, `sample`) needs the tag kept.
- **Evidence.** `lean-check.sh Rv64mc/Proof/Transcript/DuplexB.lean` -> no output, 9.4 s; `#guard_msgs` on `DuplexB.total`.

### D4. `absorb`, `sample`, `absorb_nonce` (`AbsorbB`, `SampleB`, `AbsorbNonceB`)

- **What.** `absorb`: `PreB = PreT ∧ Ground false`, post `SpongeT ∧ Ground false`. Its two abort goals: the assert (closed by the tag `0`) and the bounds check on the path with no permutation (`count ≠ 4` and `≤ 4`, so `≤ 3`); after the permutation `rv_symT` refutes it from `DuplexB.PostB`. The tag after the call is the entry's through five prologue stores (`TranscriptOkB.getMem_setMem_frame`, a store below the stack top misses an owned object). `sample`: pre unchanged, post `Ground false` (both paths store `None` into the tag before the permutation, `MachineState.getMem_setMem_eq`). `absorb_nonce`: pre `Ground false`, post `Ground true`; the callee's precondition was discharged by `rv_symT` itself.
- **Evidence.** `lean-check.sh` of each: no output (8.2 s, 3.7 s, 4.6 s).

### D5. `next_scalar`, `grind_check` (`NextScalarB`, `GrindCheckB`)

- **What.** Pre `PreT ∧ Ground false ∧ StreamPlaced`; post `PostT ∧ Ground false` (`grind_check`: `regs .x11 = 0#64 → Ground false`). Invariants `MidInvB`/`TailInvB` add the tag `0`; `next` is taken through `TranscriptOkB.nextKeep` (`NextSafeT`'s contract with the tag word kept, derived by `TContract.mono` from its frame: `next` writes its result's slot, apart from the transcript, and the stream offset at `336`); `absorb`/`absorb_nonce` through their B contracts. `total` from `kept` by `TContract.mono` and `TranscriptAtT.frameS`, as the T proofs; `out_miss` reused from the T modules.
- **Why `grind_check`'s post is only the zero-bits case.** I first stated also `r'.x10 = Ok → regs .x11 ≠ 0 → Ground true`. On `next`'s `Err` path the function returns the error word `next` stored, which `NextSafeT`'s post does not constrain, so the implication cannot be shown there. No caller needs it: after a grind of nonzero bits the protocol samples, and `SampleB` takes any ground state.
- **Why `StreamPlaced` in the pre.** `HoldsT.within` lowers `TranscriptAtT`, whose `StreamWin` has an `InWin` of the stream buffer; that buffer is decoded before the verifier runs, so `Placed` by the left disjunct at every call site. Nothing else in the proofs reads it.
- **Evidence.** `lean-check.sh` of each: no output (11.7 s, 7.7 s).

### D6. `samples` (`SamplesB`)

- **What.** `samplesBudget = 64 count + 160` (`from_elem::<E>`'s: its body has the same shape, `SamplesT`'s docstring), `PreB = PreT ∧ Fits`, `PostB = PostT ∧ (regs .x12 ≠ 0#64 → Ground m' (regs .x11) false)`. Loop invariants `LInvB` (`LInv ∧ (k + 1 < count → tag 0)`) and `AInvB` (after a sample, `LInv ∧ tag 0`); `fin_ok` takes `count ≠ 0 → tag 0`. `total`: `alloc` through `BoolB1a.allocW`'s form (heap use), `reserve` through `ReserveSpecB`, `handle_error` refuted by `CloneB.chk_ok` from `Fits` (the size check `16 count ≤ isize::MAX`), `alloc`'s `Fits` and `reserve`'s bytes and `Fits` closed by `omega` over `Fits`, the header's reads (`hdr_eq`), and `alloc`'s heap use (`hret2_19`).
- **Why.** Every caller of `samples` (six sites: `verify_bus_balance` 88, `verify_gkr_grand_products` 304, `verify_keccak` 87 and 108, `read_ood` 22, `ring_switch` 28) follows a grind and then reads the transcript again, so it needs `none` after.
- **Claims.** The budget covers the real use: the block `16 count + 7` and `reserve`'s stated charge at capacity `count`, length `0`, `(3 count + 8) 16 + 7`: `64 count + 142 ≤ 64 count + 160`.
- **Evidence.** `lean-check.sh Rv64mc/Proof/Transcript/SamplesB.lean` -> no output, 27 s; `#guard_msgs` on `SamplesB.total`.

### D7. `hash_leaf`, `MerklePath::root` (`HashLeafB`, `RootB`)

- **What.** `hlBudget = 32 n + 32` (`n = a2`, the leaf's words): the byte block `8 n + 7` and `reserve::<u8>`'s stated charge at capacity `8 n`, length `0`, `(2 (8 n) + 0 + 8 n + 8) + 7 = 24 n + 15`, total `32 n + 22 ≤ 32 n + 32`. `rootBudget regs m = 32 * (m.getMem (regs .x11 + 16)).toNat + 32`, `hash_leaf`'s over the path's leaf length. `PreBP` adds the digest's slot `Placed` (the T precondition has the slot's `InWin` but only `OffStack`); `totalP` gives the contract from `PreBP` by `TContract.mono`, `preBP_lower` lowers it (the leaf and siblings `Live`, so `Placed`; the path owned). `root`: only `hash_leaf` allocates or aborts (`hash_pair` and `memcpy` return), so `RootT.exit_ok` and `RootT.loop` are reused unchanged; the `Fits` at `hash_leaf`'s call was discharged by `rv_symT`.
- **maxHeartbeats.** `HashLeafB.total` has `set_option maxHeartbeats 800000`: `HashLeafT.total` needs 400000 already; with the budget goals' closers (tried with `try` on every goal) 400000 fails (`timeout at whnf`, line 201, and `tactic execution`, line 183), 800000 passes (22 s). Reason stated beside the option; the measurement is in the commit message.
- **Evidence.** `lean-check.sh` of each: no output (22 s, 7.5 s).

### D8. `Table` theorems (`BoolB1c`, `BoolB1c2`)

- Every `...B` is its proof at the image over `HashT.KeccakTables env` (and `hnext` where it allocates), with callees `BoolB1c`'s own B theorems, `TranscriptT3.nextSafe`, `BoolB1a.allocW`, `reserveEB`, `reserveU8B`, `RuntimeT.*`, `CopyUseT.memcpy`, `HashT.*`, `MerkleT.hashPair`. No `hend`. Every `...W` is `HoldsT.within` with the same theorem at `env.lowerHeap hE` (budget `0` for the non-allocating ones). `#guard_msgs` pins `[propext, Classical.choice, Quot.sound]` on all 18.

## Call sites: which fact discharges each new `Pre` conjunct, and who uses each `Post`

(`python3 campaign/scripts/sites2.py <name>`; owed by the callers' second contracts unless said otherwise.)

- `duplex` (`absorb` 17, `absorb_nonce` 9, `sample` 12): `PreT` unchanged, discharged inside my proofs. Post count `0` used by `AbsorbB`; tag kept by `AbsorbB`, `AbsorbNonceB`, `SampleB`.
- `absorb` (`absorb_nonce` 6, `next_scalar` 22): `Ground false` discharged inside `AbsorbNonceB` (its pre) and `NextScalarB` (`TailInvB`). Post `Ground false` used by `NextScalarB`.
- `sample` (13 sites: `verify_bus_balance` 91, `verify_gkr_grand_products` 90, `verify_layer` 170, 364, `sumcheck` 68, `samples` 49, `verify_stacked_opening` 61, `walk` 243, 386, `sample_queries` 77, closure 74's 166, 172, 332): no new pre conjunct. Post `Ground false` used by `SamplesB` and owed to the callers' invariants (T6-T9).
- `absorb_nonce` (`grind_check` 21): `Ground false` from `GrindCheckB`'s `TailInvB`. Post `Ground true` not read (the protocol samples next).
- `next_scalar` (iterator 15, `verify_bus_balance` 134, 144, 269, 301, `verify_gkr_grand_products` 20, 28, `verify_keccak` 218, 395, `read_ood` 26, `sumcheck_round_poly` 69): `Ground false` owed (the protocol: none of these reads follows a nonzero grind without a sample in between, scoping report 1.2); `StreamPlaced` owed (the decoded stream). Post `Ground false` for the caller's next read.
- `grind_check` (13 sites: `verify_bus_balance` 58, `verify_gkr_grand_products` 86, 298, `verify_keccak` 59, `verify_layer` 161, 356, `read_ood` 11, `ring_switch` 17, `sumcheck_round_poly` 125, `walk` 186, closure 74's 162, 309, 668): as `next_scalar`. Post: zero bits keep `none` (`sumcheck_round_poly`'s grinds are `grinding_bits(n ≤ 8) = 0`, scoping 1.2).
- `samples` (six sites above): `Fits samplesBudget` owed (the caller's heap accounting; `count` a protocol constant or `stack_log`). Post `Ground false` for the read that follows; heap use `samplesBudget`.
- `hash_leaf` (`root` 13): `Fits hlBudget` discharged inside `RootB` from `rootBudget`. `PreBP`'s slot `Placed` asked only by `hashLeafW`.
- `root` (`merkle` 86): `Fits rootBudget` owed by `merkle`'s B contract (not done; the leaf length equals `leaf_words` after the shape check, so the per-path budget is `32 leaf_words + 32`). Post `True`; heap use for `merkle`'s loop.

## Evidence

- `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Transcript.TranscriptOkB Rv64mc.Proof.Transcript.DuplexB Rv64mc.Proof.Transcript.AbsorbB Rv64mc.Proof.Transcript.SampleB Rv64mc.Proof.Transcript.AbsorbNonceB Rv64mc.Proof.Transcript.NextScalarB Rv64mc.Proof.Transcript.GrindCheckB Rv64mc.Proof.Transcript.SamplesB Rv64mc.Proof.Merkle.HashLeafB Rv64mc.Proof.Merkle.RootB Rv64mc.Table.BoolB1c Rv64mc.Table.BoolB1c2` -> `Build completed successfully (5464 jobs).`; the log grepped for `warning|error` in these modules: empty.
- `grep -rn "sorry\|admit\|native_decide\|bv_decide\|implemented_by\|^axiom\|maxHeartbeats"` over the new files: only `HashLeafB.lean:101: set_option maxHeartbeats 800000 in` (D7). No line over 120 characters (counted in characters); no em- or en-dash.
- `git diff 4542d129d..HEAD --stat`: only new `.lean` files, `README.md` (two insertions), `notes/total-status.md` (nine rows and one paragraph), `notes/total-correctness.md` (one bullet). No existing statement or proof changed. `git status` clean.

## Not done

- **`next_scalars` 44** (not started; time, and two obstacles). (1) Its iterator (`ScalarsIterT`, the `GenericShunt`'s `next`) must be re-proved with the tag carried (`MidInv`/`TailInv` plus tag `0`, `tail` already needs 1000000 heartbeats) over a `next_scalar` contract without `StreamPlaced` in its pre (the iterator cannot show it of the memory at its call; `NextScalarB.kept` has that form, a `totalR` from it is one `TContract.mono`). (2) The heap: the vector grows by `reserve(1)` when full, and `ReserveB.ReservePostB` bounds the new capacity only from above (`≤ 2 cap ∨ ≤ len + additional ∨ ≤ 8`), so the stated contracts give at most one push between reserves and a budget quadratic in `count` (`48 count² + 151 count + 71`); a linear one needs a lower bound `cap' ≥ 2 cap` (true of `grow_amortized`) in `ReservePostB` (track B1a's module). The quadratic one is enough for the sites (`count` 2, 3, 47, 64, a sumcheck's `2^step + 1`, `table_sumcheck`'s forms).
- **`sumcheck_round_poly` 107, `sumcheck` 85** (not started): wait on `next_scalars`. Their pre: `Ground false`, `count ≥ 2` (the `count - 2`/`count - 1` underflow), the grind's bits `0` (`count - 1 + eq ≤ 8`) so that `grind_check` keeps `none`.
- **`merkle` 78** (not started; time): 996-line total proof with four loops. Its abort paths are `root`'s (now `RootB` under `Fits`), `alloc` and the capacity check (`Fits`); `loop3` must carry `NEXT ≤ NEXT₀ + j (32 leaf_words + 32)` over the paths done (after the shape check every leaf has `leaf_words` words), `coll_ok` the collect's `Fits` of `16 paths + 7`.

## Where to look hardest

1. `TranscriptOkB.Ground` and `SpongeAt.ground_isSome`: that the tag word read is the Model's `ground` (offsets `0`, tags `0`/`1`), and `nextKeep`'s frame argument (the result's slot `Apart` from the transcript, the stream offset at `336 ≠ 0`).
2. `GrindCheckB.PostB`'s weaker form (D5) and that no caller needs `Ground true` after a nonzero grind.
3. `SamplesB`'s `LInvB`/`AInvB`: the tag fact after the first sample, and `fin_ok`'s implication on the no-sample path.
4. The budgets: `samplesBudget` against `alloc` + `reserve`'s stated charge (D6), `hlBudget` (D7), and that `RootB` really needs nothing beyond `hash_leaf`'s (`hash_pair` and `memcpy` have no stop and do not allocate).
5. `HashLeafB`'s raised heartbeats (D7).

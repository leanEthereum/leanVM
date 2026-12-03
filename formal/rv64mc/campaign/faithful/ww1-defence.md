# Defence: wave W1 of track W (`waves.md` 3.3)

- **Worktree / branch:** `leanVM-t10`, `formal/rv64mc-faithful-ww1`.
- **Base:** `aadb65608` (the waves' base); merged `ade1f7dcf` (batch I's `capture.py` fixes) at `d16ec59a8`, faithful `809c8ccdac` (T1, F1) at `7bf3c69bbc`, faithful `dddf962725` (B1, K1, T2, A0 and the later `WFcommon` rules) at `929f3b5648`, faithful `28cd9928ac` (F2, K2) at `3daa2bc0b8`, faithful `ac1f213139` (T's wt3) in the merge before the review fixes.
- **Head:** the commit of the W1 review fixes (section 6).
- **Brief:** wave W1: `Subspace::at`, `subspace_roots`, `derive_config`, `verify_whir` closure 0 (`lanes_of`), `sample_queries`, `fold_row`, and the map of `verify_stacked_opening`, under `WFcommon.md` (with "Rules from the review of batch I").
- **Commits, oldest first:**
  - `da68c403d` the W1 interface: `Whir/Repr.lean`, `Whir/Pending.lean`, `Whir/Contracts.lean`.
  - `29984e824` the map `maps/verify_stacked_opening.md`.
  - `5496c4c6b` the contract fuzz (`contracts/whir.py`, `fuzz_whir.py`, `model_whir.py`) and its logs.
  - `6defb41f9` `Subspace::at` at the image.
  - `87b66a307` `lanes_of` at the image.
  - `2396e9772` `SampleQueriesC`'s sponge writable (`DstOk`), the approved statement change.
  - `16504b3a1` `sample_queries` at the image.
  - `ea68c79cf` `derive_config` at the image.
  - `b229c3c4c` the map `maps/fold_row.md`.
  - `a6e1fced13` (wip) and `03d64d3323` `subspace_roots` at the image.
  - `7bf3c69bbc` merge of faithful `809c8ccdac` (tracks T1 and F1, the new `WFcommon` rules).
  - `42d6464e84` (the W1 proofs after the merge; `ClmulC`, `MemmoveGH`, `ReadOk`, `DstOk` from `Shared/`).
  - `40447ae374` `fold_row` at the image.
  - `929f3b5648` the merge of faithful `dddf962725`, `DuplexC` from `Shared/Contracts/Transcript.lean` (W's copy, `Whir/Pending.lean`, deleted), two more fuzz mutations, this file and the `status.md` rows.
  - `3daa2bc0b8` the merge of faithful `28cd9928ac` (the free lemmas now `Shared/Lemmas/Free.lean`).
  - the merge of faithful `ac1f213139`, then the W1 review fixes (section 6, `review-ww1.md`).

The lead wrote the interface and this defence; sub-agents did the map, the fuzz and the proofs (A: `lanes_of`, `sample_queries`; B: `Subspace::at`, `subspace_roots`; C: `derive_config`, `fold_row`'s map; D, alone once track W's budget became one agent: the post-merge repair and `fold_row`). Every Lean command ran through a track wrapper (at most two W1 Lean commands at once) over `lean-slot.sh` with `LEAN_SLOT_NOSCOPE=1` and the coordinator's slot settings of the moment (6, then 12, 16, 12 slots). Stale language-server workers of finished agents were killed.

## 1. The interface (`da68c403d`, amended by `2396e9772`)

### 1.1 Where the statements live

- **What.** `Rv64mcFaithful/ProofF/Whir/Repr.lean` (`abuf`, `SlotH`, `ProtH`, `WordsH`, `SubspaceAtH`, `WhirConfigAtH`, `OffBlocksH`, `FreshH`, and the bridge `ProtH.of_offFree`; `ApartH` was dropped for `Shared`'s `Apart`, section 6), `Whir/Contracts.lean` (the six contracts), `Whir/Pending.lean` (`ClmulC`, `MemmoveGH`, `DuplexC`; deleted since, section 4).
- **Why.** `waves.md` 2.2 makes W the owner of `SubspaceAtH` and `WhirConfigAtH` in `Shared/Repr/Whir.lean`, whose `RingWeightAtH` is T's; `WFcommon.md` section 1 lets only the lead change `Shared/`. So they live in W's area. **Proposal:** move `Repr.lean` to `Shared/Repr/Whir.lean` at merge. The six contracts are consumed only inside track W (`verify_stacked_opening`, `GluedWeight::evaluate`), so one `Contracts.lean` holds them rather than six `<Fn>/Defs.lean` (each proof's cut predicates are in its own `<Fn>/Defs.lean`).
- **Pending callee statements** (brief: "state it in a module of your own and flag it for reconciliation"), in namespace `Rv64mc.ProofF.Whir.Pending` so that the owners' `def`s cause no clash at merge:
  - `ClmulC`: verbatim F1's (`Shared/Contracts/Field.lean`, track F's `ed4b1d0c9`), proved there as `Field.Clmul.total_image`.
  - `MemmoveGH`: verbatim T1's (`ProofF/Mem/Defs.lean`, track T's `346e62c79`).
  - `DuplexC`: **not yet stated by its owner (T2).** Proposed: `∀ r, HoldsTH` with `Pre := SpongeAt m (a0) r ∧ DstOk env sp a0 328`, `Post := SpongeAt m' a0 r.duplex`, write set `StackW` plus the sponge's 328 bytes, no stop. `SpongeAt` is the legacy `Spec/Transcript/Repr.lean`'s (Env-free; `GenF.Layouts.Sponge` equals the legacy layout, checked by diffing the two generated files). **Reconcile with T2's statement**: if T2's differs, `SampleQueries.total_image`'s `hdup` is re-pointed (its proof uses only `Pre`, `Post` and the write set as above).

### 1.2 The six contracts, exactly

All are in `Rv64mc.ProofF.Whir`. Common: `SretOut n regs _ a := regs.x10 ≤ a < regs.x10 + n`; `FreshH live live' bufs := live'.Perm (bufs ++ live) ∧ ∀ b ∈ bufs, b ∉ live`; `abuf n := if n = 0 then 0 else alignSize n`; `SlotH sp a n := a % 8 = 0 ∧ sp ≤ a ∧ a + n ≤ 0xc0000000`; `ProtH env live sp a n`: `a + n < 2^64` and every byte of the range outside the callee's stack, outside the allocator's static, and in a block of `live` wherever it is in the heap.

- `LanesOfC env p i need := ∀ row, ContractTH env p i need (LanesPre env row) (LanesPost row) (SretOut 24) (lanesP row) (lanesP row)`; `LanesPre`: `own = []`, `SlotH sp a0 24`, `a3 = row.length`, `row = [] ∨ WordsH env live sp m a2 row ∧ Apart a0 24 a2 (8 len)` (8-aligned, `ReadOk`, `ProtH`, the words, slot apart from the row; guarded since section 6); `LanesPost`: `∃ bufs, EVecAtH m' a0 ((lanesOfRust a1.toNat row).map limbs) bufs ∧ FreshH live live' bufs`; `lanesP := abuf (16 * (lanesOfRust a1.toNat row).length)`.
- `SubspaceAtC env p i need := ∀ s, ContractTH … (AtPre env s) (AtPost s) (SretOut 24) (atP s) (atP s)`; `AtPre`: `own = []`, `SlotH sp a0 24`, `a1` 8-aligned, `ReadOk` and `ProtH` for its 48 bytes, slot apart, `∃ bs, SubspaceAtH m a1 s bs ∧ ∀ b ∈ bs, b ∈ live`; `AtPost`: `∃ bufs, KVecAtH m' a0 ((s.at (ofBitVec a2)).map toBitVec) bufs ∧ FreshH`; `atP := abuf (8 * s.roots.length)`.
- `SubspaceRootsC := ContractTH … RootsPre RootsPost (SretOut 24) rootsP rootsP`; `RootsPre`: `own = []`, `SlotH sp a0 24`; `RootsPost`: `match subspaceRootsRust a1.toNat with | some roots => ∃ bufs, KVecAtH m' a0 (roots.map toBitVec) bufs ∧ FreshH | none => False`; `rootsP := 48 * a1.toNat + 128`.
- `DeriveConfigC := ContractTH … ConfigPre (ConfigPost env) (SretOut 64) configP configP`; `ConfigPre`: `own = []`, `SlotH sp a0 64`; `ConfigPost`: `match deriveConfigRust a1.toNat a2.toNat with | some c => ∃ bufs, WhirConfigAtH env m' (a0 + Ok.f0) c bufs ∧ FreshH | none => m'[a0 + tagOffset] = Err.tag ∧ live' = live`; `configP := 256`.
- `SampleQueriesC := ∀ t, ContractTH … (QueriesPre env t) (QueriesPost t) QueriesOut queriesP queriesP`; `QueriesPre`: `own = []`, `SlotH sp a0 24`, `a2 ≠ 0`, `SpongeAt m (a1 + sponge) t.sponge`, `ReadOk`, **`DstOk`** (added, 1.3), `ProtH` for the sponge's 328 bytes, slot apart from the sponge; `QueriesPost`: `match (sampleQueriesRust a2 a3.toNat).run t with | some (qs, t') => (∃ bufs, U64VecAtH m' (a0 + Ok.f0) qs bufs ∧ FreshH) ∧ SpongeAt m' (a1 + sponge) t'.sponge | none => m'[a0 + tagOffset] = Err.tag ∧ live' = live`; `QueriesOut`: the slot or the sponge; `queriesP := abuf (8 * a3.toNat)`.
- `FoldRowC := ∀ values rs, ContractXTH … (FoldPre env values rs) (FoldPost values rs) (fun _ _ _ => False) (fun _ _ => 0) (fun _ _ => 0) (FoldFail values rs)`; `FoldPre`: `SlotH sp a0 24`, `EVecAtH m a0 (values.map limbs) own`, `a3 = rs.length`, `RoundsAt m a2 rs` (legacy, Env-free), `ReadOk`, `ProtH`, `rs = [] ∨ a2 % 8 = 0 ∧ OffBlocksH own a2 (32 len)` (guarded since section 6); `FoldPost`: `(∃ v, foldRowRust values (ofBitVec a1) rs = some v ∧ r'.x10 = (limbs v).1 ∧ r'.x11 = (limbs v).2) ∧ live'.Perm (live.filter (· ∉ own))`; `FoldFail := foldRowRust values (ofBitVec a1) rs = none`.

### 1.3 Decisions in the statements

- **Two-sided.** Each `Result` post is a `match` on the Model with the tag pinned in both arms (`Ok`'s niche is excluded by the `Vec`'s `cap < 2^61`, `VecAtH`'s `ptr + sz cap < 2^64`); the plain-value posts are `∃ v, Model = some v ∧ …` (`FoldPost`), never `∀ v, … →`. `SubspaceRootsC`'s `none` arm is `False`: `subspaceRootsLoop` fails only on an empty layer, which `log_n` iterations never reach, so the post claims the Model succeeded. `Fail` (`WFcommon.md` "Rules from the review"): only `FoldRowC` has one, the Model's `none` (`assert_eq!(values.len(), 1)`); every other contract is `ContractTH` (stop only without `Room`), the `capacity_overflow` panics included, since there `P` (charged in `Nat` from the arguments) exceeds the heap.
- **`sample_queries` at block length 0** (claim, refutable): the compiled power-of-two test `x & (x - 1) == 0` (labels 15 to 17) passes `0`, which `log2StrictRust` rejects, so `a2 ≠ 0` is a precondition, as the legacy `sampleQueriesSpecN`. Both `verify_whir` sites pass `1 << (mu + rate)` (the fixtures: `2^9` to `2^17`).
- **Drift equals peak.** `PostRel`'s `D` bounds the *end* of every new block above `τ`, and a later block may sit above an earlier freed one (`Canon.alloc_hi` per allocation), so `D` is the sum of every allocation of the call, as `P` is. `rootsP = 48 n + 128` bounds the layer (`8 n`) plus `roots` doubling from capacity 1 (via 4) to at most `max 4 (2 n)`, every buffer `alignSize`-charged: at most `40 n + 96`. `configP = 256` bounds two vectors grown `1 → 4 → 8` (at most 7 levels): `2 (16 + 32 + 64) = 224`.
- **The statement change** (approved by the coordinator; commit `2396e9772`). Before: `QueriesPre` gave the sponge `ReadOk`, `ProtH`, `ApartH` only. Counterexample (agent A): the sponge's `ground` `Some`, `count = 1`, block length 2, with `Room`: the code stores the ground tag `0` at the sponge (label 82) and returns `Ok`, so with the sponge in the static data `env.Static m'` (part of `HoldsTH`'s post) fails; and `DuplexC`'s `DstOk` could not be discharged from that `Pre`. After: `DstOk env sp (spongeAddr regs) 328` added after `ReadOk`. Every user re-pointed (only `SampleQueries`, proved against the new form); `contracts/whir.py` checks it; capture re-run (`run_capture_whir_932.log`). Following the coordinator's note, every other W1 `Pre` was re-checked for a written region given only `ReadOk`: the slots are `SlotH` (caller's frame), `fold_row`'s buffer is owned (`own`), the row, the subspace and the rounds are only read.
- **The `queries` slice as static data** (since section 6, S1). `WhirConfigAtH` states every word of the slice as an `env.data` entry, `(q + 8 k, queries[k]) ∈ env.data`, so `WindowsH.data_ok` gives each word's window and alignment and `env.static_data` its value in every later state with `env.Static`. It first asked only `[env.staticLo, env.staticHi)` and the words in `m`, which gives neither (section 6). `DeriveConfig.total_image` asks `DeriveConfig.data ⊆ env.data` (the table and all 46 slices of `WHIR_QUERIES`, `[0xa0000bb8, 0xa0001928)`); E's environment must provide those words.

## 2. The fuzz (`5496c4c6b`, `2396e9772`, and the commit that adds this file)

- **Claims.** Every `Pre` held at every dynamic call on the fixtures, every post, frame, heap post, drift, peak and stop held there and on 3,000 random states per contract, and one mutation per contract was caught.
- **Evidence** (from `campaign/faithful/contract-fuzz/`, `W` the 36 fixture words files of batch I, 72 runs with `--flips 1`; the tool as fixed by `ade1f7dcf`: stop hooks, strict `StackW` frames for shape `none`, windows):
  - `python3 -I capture.py --mode contracts --contracts whir --flips 1 --seed 932 --jobs 12 $W/*.words`: `72 runs, 22776 calls checked, 0 failures (Pre 0, other 0), 0 shadow/ABI errors … (DeriveConfigC 14, DuplexC 12740, FoldRowC 2649, LanesOfC 2649, SampleQueriesC 39, SubspaceAtC 4620, SubspaceRootsC 65 calls; Pre fails 0, other failures 0)` (`run_capture_whir_932.log`; `931` before the `DstOk` conjunct: 22804 calls, 0 failures).
  - `python3 -I fuzz_whir.py <fn> 3000 <seed>` (`run_fuzz_whir_<fn>_94{1..7}.log`), each `0 failures`: lanes (halt 2 without `Room` 279, return 2721), at (346, 2654), roots (587, 2413; `log_n` 0 to 69, 100 to 128, `2^28` to `2^64 - 1`), config (halt 58, `Err` 2471, `Ok` 471), queries (halt 555, `Err` 741, `Ok` 1704; non-powers of two, depth 0, `count` 0 to `2^64 - 1`), fold_row (halt where the Model fails 792, return 2208), duplex (return 3000).
  - `python3 -I model_whir.py 300 921`: `1871 cases evaluated by Lean, 0 differ` (the Python references against `lanesOfRust`, `subspaceRootsRust`, `deriveConfigRust`, `SubspaceRust.at`, `foldRowRust`, `sampleQueriesRust`, `SpongeRust.duplex`).
  - Two mutations added for `WFcommon`'s K2 rule (a mutation touching a `Pre` and one touching a stop), by `fuzz_whir.py`: `queries-pre-bl0` (drops `a2 ≠ 0` and lets the generator pass block length 0): `1000 cases, 225 failures; FAIL post/frame/heap 225` (`run_fuzz_whir_mutation_queries-pre-bl0_961.log`); `foldrow-stop-room` (the stop allowed only without `Room`): `1000 cases, 239 failures; FAIL stop 239` (`run_fuzz_whir_mutation_foldrow-stop-room_962.log`). `sample_queries`' random sponges are no longer placed in the input region (the sponge is written: `DstOk`); re-run `python3 -I fuzz_whir.py queries 3000 948`: `3000 cases, 0 failures; halt 2 (no Room) 539, ret Err 764, ret Ok 1697` (`queries_945` predates the `DstOk` conjunct).
  - **Conjunct coverage** (`WFcommon`'s K2 rule): `contracts/whir.py`'s `pre` checks, per contract, `SlotH`, the `WordsH`/`ReadOk`/`DstOk`/`ProtH`/`Apart`/`OffBlocksH` of each region, `SubspaceAtH`'s two headers and their blocks in use, `SpongeAt`, the `EVecAtH` header and `own` in use; `a3 = row.length`, `a3 = rs.length` and `RoundsAt` hold by construction (the ghost lists are read off memory at those registers); `post` checks the Model value, the tags, `WhirConfigAtH` (including the slice's words), `FreshH` through capture's heap post, and `SpongeAt` of the next sponge. Paths the fixtures never reach got unit states: the `Err` exits (`config` 2,471, `queries` 764), the stops without `Room` (all six), `fold_row`'s Model failure (792); `QueryCountLadder` and the empty layer are unreachable, refuted in the proofs.
  - Mutations (`run_capture_mutation_<m>_95x.log`), each caught: `lanes-noreverse` 56 of 116, `at-root` 205 of 205, `roots-layer-off` 5 of 5, `config-rate-off` 1 of 1, `queries-no-ground` 3 of 3, `foldrow-pair` 116 of 116, `duplex-out-short` 663 of 663 (frame).
- **Not reached:** `QueryCountLadder` (no table entry has the wrong length: `deriveConfigOk_window`, and C's `entryOk_all`), `subspace_roots`' empty layer, block length 0 (excluded by `Pre`).
- **Call-site facts** (for `Pre` discharge at W4, `sites2.py` and the capture): every `sret` is 8-aligned in the caller's stack; `lanes_of` (VSO `0x8000642c`, `0x800071e8`): `a1` the level as a value (0 to 3 seen), the row in a live heap block (64 or 32 words); `Subspace::at` (VSO `0x80006374`, `0x8000721c`, `GluedWeight::evaluate` `0x800116a4`): header in the caller's stack, `roots`, `inverses` live blocks of equal length; `subspace_roots` (`0x8000599c`, `0x80011468`): `log_n` 2 to 14; `derive_config` (`0x8000582c`); `sample_queries` (`0x80006168`, `0x80007134`): the transcript in the caller's stack; `fold_row` (`0x80006444`, `0x80007200`): header in the caller's stack, buffer the owned block, rounds a live block apart from it; `Sponge::duplex`: the sponge in the caller's stack at all 60 sites.

## 3. The theorems

Each image theorem is pinned to `[propext, Classical.choice, Quot.sound]` by `#guard_msgs in #print axioms`.

### 3.1 `lanes_of` (`87b66a307`): closed

```lean
theorem Rv64mc.ProofF.Whir.LanesOf.total_image {env : EnvH} (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hneed : GenF.Needs.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.Closure0 ≤ need) :
    LanesOfC env (liftProg GenF.fns) GenF.Idx.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.Closure0 need
```

Hypotheses: `hae` only. Parts `Whir/LanesOf/{Defs,Fin,Ext,Zero,ExtLoop,ZeroLoop,Store}.lean`, `LanesOf.lean`; `capacity_overflow` refuted (a row in a window has `len < 2^29`). Heaviest: `ext_body` 104k, `zero_ok` 98k, `zero_body` 82k, `ext_ok` 74k, `fin` 54k heartbeats, no raise; 4 to 8 s a module; 1,153 lines; about 62 agent-minutes.

### 3.2 `sample_queries` (`16504b3a1`): image, `DuplexC` open

```lean
theorem Rv64mc.ProofF.Whir.SampleQueries.total_image {env : EnvH} (hae : env.alloc = AllocEnv.image)
    (hmul : (0xa00003d0#64, 0x0218a392cd3d5dbf#64) ∈ env.data)
    (htab : ∀ k (h : k < 9), (0xa0000640#64 + BitVec.ofNat 64 (8 * k), tabW[k]) ∈ env.data)
    (hdup : Shared.DuplexC env (liftProg GenF.fns) GenF.Idx.Verifier.Transcript.Sponge.Duplex
      GenF.Needs.Verifier.Transcript.Sponge.Duplex)
    {need : Nat} (hneed : GenF.Needs.Verifier.Whir.SampleQueries ≤ need) :
    SampleQueriesC env (liftProg GenF.fns) GenF.Idx.Verifier.Whir.SampleQueries need
```

`hmul`, `htab`: the `trailing_zeros` de Bruijn multiplier and table (the table at `0xa0000643`, unaligned, so the nine doublewords from `0xa0000640`); the lead checked all ten words against `out/genF.elf`'s segment. `grow_one` refuted (`k < count = cap`). Parts `Whir/SampleQueries/{Defs,Depth,Entry,Alloc,Outer,Chunk,Push,Fin,Frame,Sponge}.lean`. Heaviest: `alloc_ok` 220k (raised to 330k: one executor run over the allocation and the depth read), `fin` 153k, `outer` 123k, `entry` 92k; 2 to 11 s a module; 1,716 lines; about 77 agent-minutes.

### 3.3 `Subspace::at` (`6defb41f9`): image, `ClmulC` open

```lean
theorem Rv64mc.ProofF.Whir.SubspaceAt.total_image {env : EnvH} (hae : env.alloc = AllocEnv.image) {needC : Nat}
    (hC : Shared.Contracts.ClmulC env (liftProg GenF.fns) GenF.Idx.Verifier.Field.Clmul needC) {need : Nat}
    (hneed : 0xc0 + needC ≤ need) :
    SubspaceAtC env (liftProg GenF.fns) GenF.Idx.Verifier.Whir.Subspace.At need
```

Parts `Whir/SubspaceAt/` (`Entry`, `Loop` over the zip with `grow_one` refuted by `k < roots.len()`, `Fin`, and `Bits`: the inlined reduction and squaring identities, `Keep`, `Mk`, `Step`). Heaviest: `Entry.entry` 394k (raised to 600k: prologue and the inlined allocation in one run), `Loop.loop` 132k, `Fin.fin` 105k; checks 19 s, 7.1 s, 5.0 s; 1,306 lines.

### 3.4 `derive_config` (`ea68c79cf`): image, `MemcpyGH` open

```lean
theorem Rv64mc.ProofF.Whir.DeriveConfig.total_image {env : EnvH} (hae : env.alloc = AllocEnv.image)
    (hdata : ∀ q ∈ data, q ∈ env.data) {needG : Nat}
    (hcpyG : MemcpyGH env (liftProg GenF.fns) GenF.Idx.Memcpy needG) {need : Nat}
    (hneed : 208 + max 224 (144 + needG) ≤ need) :
    DeriveConfigC env (liftProg GenF.fns) GenF.Idx.Verifier.Whir.DeriveConfig need
```

`DeriveConfig.data` (`DeriveConfig/Table.lean`): the 120 words of `WHIR_QUERIES` and its 46 slices, from the GenF link and words; `entryOk_all`, `configOk_all` by `decide +kernel` over the window. `MemcpyGH` enters only through `Alloc.alloc_image_m` (`grow_one`'s `MemcpyH`, `memcpyH_of_G`). The `QueryCountLadder` branch (label 175, two frees) is refuted. Parts `Entry` 55k, `AllocF` 112k, `AllocR` 205k (310k), `Grow0` 87k, `Grow1` 366k (550k), `LoopA` 263k (400k), `LoopB` 490k (740k), `LoopC` 156k, `Exit` 546k (820k), each raise with its reason beside it; 10 to 40 s a part; 2,673 lines; about 124 agent-minutes (with the `fold_row` map).

### 3.5 `subspace_roots`

(`03d64d3323`): image, `MemmoveGH` and `MemcpyGH` open.

```lean
theorem Rv64mc.ProofF.Whir.SubspaceRoots.total_image {env : EnvH} (hae : env.alloc = AllocEnv.image)
    (hdat : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data) {needM needC : Nat}
    (hM : Shared.MemmoveGH env (liftProg GenF.fns) GenF.Idx.Memmove needM)
    (hC : BytecodeNew.MemcpyGH env (liftProg GenF.fns) GenF.Idx.Memcpy needC) {need : Nat}
    (hnM : 0x1d0 + needM ≤ need) (hnC : 0x1d0 + max 224 (144 + needC) ≤ need) :
    SubspaceRootsC env (liftProg GenF.fns) GenF.Idx.Verifier.Whir.SubspaceRoots need
```

(`hM` was `Pending.MemmoveGH` at `03d64d3323`, re-pointed after the merge.) `hdat`: the mask word of the inlined carry-less product. `MemcpyGH` enters only through `alloc_image_m` (`RawVecK`'s `grow_one`). The peak is proved by `growStep_hi` (after a grow the top is at most `τ + alignSize (8 n) + 16 rcap`, `rcap ≤ max 4 (2 n)`); `Vec::with_capacity`'s overflow forces `n ≥ 2^60` (no `Room`); `assert_failed` (empty layer) refuted. Parts in `Whir/SubspaceRoots/` (14 files) plus `SubspaceRoots.lean`, `SubspaceRootsImage.lean`; 2,920 lines. Heartbeats: `Inner.inner` 254,393 (limit 400k) since section 6 (it was 1,677,389, over the 1M rule; the four bit identities are now `Code.lean`'s `rev_code` 1.9k, `clmulLow_code` 1.6k, `step_code` 521k, limit 800k); every other declaration under the default (`fin` 195k, `reverse_netR` 183k, `outer` 158k, `grow` 143k, `entryB` 140k, `entryA` 128k, `fillEnd` 119k, the rest less); other modules under 45 s. `SubspaceRoots/Calls.lean` imports one built legacy module, `Rv64mc.Proof.Transcript.Bytes` (byte lemmas), which the rule against building the legacy trees allows since it is built already. Two invariants were narrowed with their consumers (`ExitI`, `RetI` carry only the slots the `n = 0` exit writes; `entryB`'s fill continuation needs `1 < n`). `Subspace::at` and `subspace_roots` took about 216 agent-minutes together.

### 3.6 `fold_row` (`40447ae374`): closed

```lean
theorem Rv64mc.ProofF.Whir.FoldRow.total_image {env : EnvH} (hae : env.alloc = AllocEnv.image)
    (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data) {need : Nat}
    (hneed : GenF.Needs.Verifier.Whir.FoldRow ≤ need) :
    FoldRowC env (liftProg GenF.fns) GenF.Idx.Verifier.Whir.FoldRow need
```

Environment facts only: `clmul` by `Field.Clmul.total_image`, the inlined free by `Alloc.Deallocate.total_image`, `assert_failed` by `Runtime.Panics.assertFailedUsizeUsize_image`; the stop is exact (`a0 = 2` exactly where `foldRowRust` is `none`). The inlined products reuse track F's `Shared/Lemmas/{FieldBlocks,FieldModel,Exec}.lean` (merged at `809c8ccdac`). Parts in `Whir/FoldRow/`: `Defs`, `Values` (stored limbs equal `eMul`), `Body` (labels 282 to 918: `body` 680k, raised to 1.05M; `body2` 802k, raised to 1.2M; one inner pass's three products, each run a stretch with `total_upd`; 47 s), `Inner` (the loop), `Spread` (the 24 mask planes, 277k, raised to 420k), `Affine` (two `clmul` calls, both reductions, the `half = 0` path, 177k), `Back`, `Outer`, `Pro` (prologue, 290k, raised to 450k), `Exit` (the exact stop, the free, `exit` 69k, `exit2` 46k: one `exit` theorem hit kernel deep recursion, split rather than raising `maxRecDepth`), `FoldRow.lean` (`total` 30k), `FoldRowImage.lean`; 1,963 lines; about 145 agent-minutes. Note for callers: an empty row may have `cap > 0`, so the buffer's block facts follow `0 < cap`.

## 4. After the merge of faithful `809c8ccdac`

- **Hypotheses that became imports** (the coordinator's request): `Pending.ClmulC` is now `Shared.Contracts.ClmulC` (`Shared/Contracts/Field.lean`), `Pending.MemmoveGH` is `Shared.MemmoveGH` (`Shared/Contracts/Mem.lean`), `BytecodeNew.ReadOk`/`DstOk` are `Shared.ReadOk`/`DstOk` (the same `def`s; `BytecodeNew/Cut.lean` re-exports them), and at the merge of `dddf962725` `Pending.DuplexC` is `Shared.DuplexC` (`Shared/Contracts/Transcript.lean`, T2's, cleared at `a162425533` and unchanged at `d1befeef4f`: identical to W's copy), so `Whir/Pending.lean` is deleted. `MemcpyGH` was already T's statement (now `Shared.MemcpyGH`, re-exported by `BytecodeNew`). The restatements were verbatim, so only names changed. W1 uses no other T2 contract (`SampleC`, `MerkleC`, `SumcheckC`, `TranscSlotPre` are for W2 to W4). A0's allocator-site contracts arrived after every W1 proof was written; W1 does not use them (adopting them would mean rewriting finished proofs); W2 onward will.
- **The repair** (`42d6464e84`): `Shared/Repr/Vec.lean` now imports `Rv64mc.Core.Repr`, so inside its namespace `Layouts.Vec.cap` (and `.ptr`, `.len`) resolves to the legacy `Rv64mc.Layouts.Vec.*` (equal offsets) rather than GenF's; the W simp sets were re-pointed. **For the lead:** `VecAtH`'s statement no longer reads off the GenF layout (same values). `UsizeVecAtH` is over `usizeBytes` (unfolded in `DeriveConfig/Exit`); `SubspaceAt.le_alignSize` duplicated `Shared.le_alignSize` and is deleted.
- **The later `WFcommon` rules, checked against every W1 contract, no statement changed** (window facts for every region loaded: `ReadOk` for the row, the subspace header, the sponge and the rounds, heap blocks in use for the buffers, `env.data` words for the tables; `FoldRowC`'s `Fail` is where the Model itself fails, not a Rust-only panic): alignment of doubleword-read buffers (`SlotH`, `WordsH`, `a1 % 8` for the subspace, `a2 % 8` for the rounds, `SpongeAt.aligned`; heap buffers are blocks in use, 8-aligned by `Canon`); `OffFree` for regions written or read across the callee's own allocations (`ProtH` is exactly that: outside the callee's stack and the allocator's static, and inside a block in use wherever it is in the heap; the slots are in the caller's frame, above the heap); bottom-tested loops (the loops of `lanes_of`, `Subspace::at`, `sample_queries`, `subspace_roots` test emptiness before the first read; `fold_row`'s `half = 0` path is proved in `Affine`); chainable posts (what a caller passes again: the subspace, the rounds, the row, the transcript outside its sponge, is outside `Out` and protected, so the frame keeps it at the same address; the sponge, in `Out`, is restated by the post at the same address).

## 5. Helpers proposed for `Shared/` (not moved: the lead's)

- `aff_err` (twice: `LanesOf/Ext.lean`, `SampleQueries/Alloc.lean`; mirrors `BytecodeNew.Grp.aff_err`): one shared lemma in `Heap/`.
- `eq_two_pow`, `log2_some` (`SampleQueries/Depth.lean`; the first restates `Model/Complete/A3`'s private `eq_two_pow_of_log2Strict`).
- `sponge_keep`, `tag_some`, `tag_none`, `ground_none` (`SampleQueries/Sponge.lean`, `Frame.lean`): for T's `TranscriptAtH`.
- `Wp`, `Kp.step`, `Wp.of_step`, `Wp.of_heapW`, `Wp.blk`, `allocAt_blk`, `allocAt_store`, `get_swap`, `step_keep`, `heapW_keep`, `grow_keep_stk`, `grow_step` with `post_hi`, `hs_grow`, `growLive_ne`, `copied_word`, `word_of_memNat`, `hdrCap_of`, `hdrPtr_of` (`DeriveConfig/Defs.lean`, `Grow.lean`): a part's write set and reading a `grow_one` post.
- `memmove_keep`, `moved_common`, `shift_word`, `growStep_hi`, `grow_heapW`, `copied_word` (a second copy, beside `DeriveConfig`'s), `readOk_heap`, `dstOk_heap`, `alignSize_eight`, and the offset-chain lemmas `stores`, `stores_getO`, `lookupO`, `stores_self`, `stores_overwrite` (`SubspaceRoots/Calls.lean`, `Defs.lean`).
- `Whir/Repr.lean` itself, to `Shared/Repr/Whir.lean`.

## 6. The W1 review fixes (`review-ww1.md`, one round)

- **S1 (statement change, `WhirConfigAtH`).** Before: `… ∧ let q := m[a + queries + ptr]; env.staticLo ≤ q ∧ q + 8 len ≤ env.staticHi ∧ ∀ k < len, m[q + 8 k] = queries[k]`. The reviewer's kernel-checked witnesses (`CexCfg.lean`: `cfg_unaligned`, pointer `0xa0000bb9`; `cfg_nowindow`, pointer `0x90000000` with `inWindow q 8 = false`) show the post admits a slice the consumer's `ld` of `config.queries[level]` (`0x80006150`) cannot read. After: `… ∧ ∀ k (h : k < len), (m[a + queries + ptr] + 8 k, queries[k]) ∈ env.data`, the reviewer's preferred form. Proof: `DeriveConfig/Exit.lean` now gives `E.hdata _ (hqd k hk)` (from `entryOk_all`; all 60 ELF entries are 8-aligned in `[0xa0000bb8, 0xa0001928)`); `hlo`, `hhi` (the static window) became unused and were dropped from `Ent`, `total` and `total_image`, so `DeriveConfig.total_image` has fewer hypotheses. Python: `DeriveConfigC.post` checks the pointer 8-aligned and the slice inside `DeriveConfig.data`'s window `[0xa0000bb8, 0xa0001928)` (S5), not all of `.rodata`.
- **S2.** `LanesPre`'s `WordsH` and slot apartness are under `row = [] ∨`; `FoldPre`'s alignment and `OffBlocksH` under `rs = [] ∨` (the code reads neither pointer when empty: `beq s1, zero`, `beq a3, zero`). Proofs: `LanesOf.row_al` (alignment where the row is not empty; `omega` uses the disjunction), `row_kept`, `row_win` by cases; `FoldRow.lean` resolves the disjunction from `k < rs.length`. The fuzz generators now pass odd pointers, even on the slot or the buffer, for empty rows and rounds.
- **S3.** `Whir/SampleQueriesFrame.lean`: `sampleQueries_frame : (sampleQueriesRust bl n).run t = some (qs, t') → SpongeOnly t t'` (the reviewer's proof, axioms `[propext, Quot.sound]`), the Model half `verify_whir` needs; listed in `status.md`.
- **S4.** `ApartH` dropped; the contracts use `Rv64mc.Spec.Transcript.Apart` (what `Shared` exports as `Apart`). `ProtH.of_offFree` (`Repr.lean`): `OffFree`, no wrap, live blocks in the heap and the range outside the callee's stack give `ProtH`.
- **S5.** Besides S1's window check, a mutation on an error arm: `config-err-tag` (`DeriveConfigC`'s `Err` arm expects another tag), caught on 2,477 of 3,000 states (`run_fuzz_whir_mutation_config-err-tag_974.log`). Re-runs after S1 and S2, each 0 failures: `run_fuzz_whir_config_971.log` (Err 2,501, Ok 441, no `Room` 58), `lanes_972` (2,751 returns, 249 stops), `foldrow_973` (2,227 returns, 773 Model failures), `run_capture_whir_975.log` (72 runs, 21,960 calls).
- **P1.** `SubspaceRoots.total_image` takes `hnC : 0x1d0 + max 224 (144 + needC) ≤ need` and `grow_one` at `max 224 (144 + needC)` (the reviewer's fix); an `example` in the module applies it at `GenF.Needs.Verifier.Whir.SubspaceRoots` (688) with `memmove` and `memcpy` at 16.
- **P2.** The cost of `Inner.inner` was the four `rv_mem` identities, not the executor (a probe with them as `sorry`: 255k). They are now `SubspaceRoots/Code.lean`, stated as the executor's terms (extracted with `extract_goal`) and proved there; `step_code` first folds the inlined low product by `clmulLow_code`, which avoids `ac_rfl` over the unfolded `Model.clmulLow` (it was 1.42M in context). `Inner.inner` 254k, limit 400k.
- **P3.** All twelve `maxRecDepth 8192` were removed and the modules rebuilt: three are needed and have their reason beside them (`Push.spR_le`, `Fill.off_le`: the closing `omega` over `2 ^ 64` and a 64-bit literal's `toNat`; `Inner.inner`: the continuations' `rfl`s on the chain of stores); the other nine are gone.
- **D1.** Sections 3.5 and 3.6 in order; "Not done" no longer lists the cut.
- **Merges.** `28cd9928ac` (`3daa2bc0b8`) and `ac1f213139`: `VecAtH`'s header words are now `GenF.Layouts.Vec.*`, and W's simp sets name `GenF.Layouts.Vec.cap`/`ptr`/`len` (`LanesOf/Fin`, `FoldRow`, `SubspaceAt/Step`, `DeriveConfig/Exit`, `SampleQueries/Fin`). For W4, the map records F's new `MultilinearEvalEPre` apartness (`f671125ee2`); `verify_stacked_opening` does not call `stack_offsets`.

## Not done

- **Closure** (the lead's at merge): `ClmulC`, `MemmoveGH`, `MemcpyGH`, `DuplexC` are the `Shared/Contracts` statements, proved at the image by `Field.Clmul.total_image` (with the data fact `(0xa0000348, 0x8888888888888888)`), `Mem.memmove_image`, `Mem.memcpy_image`, `Transcript.duplex_image` (`KeccakFData`, `stackLimit % 8 = 0`); plugging them in leaves `Subspace::at`, `subspace_roots`, `derive_config` and `sample_queries` with environment facts only.
- **Map remarks for W4** (`maps/verify_stacked_opening.md`): `verify_stacked_opening` observed scoped (not `alloc`); its `root` argument is overwritten in place (`Out` must include the caller's 32 bytes); `Transcript::sample` is inlined at four sites (a `TranscriptAtH` lemma from `DuplexC` is needed); the pilot's `Region`/`Loop`/`Chain` frames need re-stating with a `WrN` frame.

## Where to look hardest

- `FreshH` with `D = P` (1.3): whether a caller can use `PostRel` at the summed drift without overcharging at W4.
- `SubspaceRootsC`'s `none => False` and `rootsP`'s geometric bound.
- `DeriveConfig.data` and `Table.lean` (hand-listed slices) and the window hypothesis as an environment fact.
- `SubspaceRoots/Code.lean` (the executor's terms verbatim; `step_code`'s `ac_rfl`) and `FoldRow.Body`'s two raises (1.05M, 1.2M limits; uses 680k, 802k).
- `FoldRow.lean`'s `total`: `ProtH`, `ReadOk`, `RoundsAt`, `OffBlocksH` into the parts' window and keep facts, and `Exit`'s `HeapPost` (`live.erase b`).
- `SampleQueries`' `alloc_ok`/`outer` (one `first` list closes the executor's side goals; linters for unused tactics disabled there, with the reason) and the `IJ` cut in `Chunk.lean`.

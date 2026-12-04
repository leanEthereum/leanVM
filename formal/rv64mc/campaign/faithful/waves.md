# Phase P: the proof waves over the faithful image

The plan for proving every remaining function of the faithful image (`imageF.sha256` `8174ecc2…`, `Rv64mc/GenF/`), then `walk` and `main`, then the three verdicts at `maxInputWords = 2^24` and the switch. Planning batch, read-only over the proofs: the data is `inventory.md`, `pilot-costs.md` (section "Batch P1"), `heap-framework.md`, the P0 and P1 defences and reviews, and a fresh call graph (`python3 -I campaign/scripts/callgraph.py . OUT.json GenF`: `reachable 136 of 143 instrs 44997`) with per-function call and allocator-site counts read off the templates (`Lcall … [L.<callee>.idx]`). Every worker follows `WFcommon.md`. The ledger is `status.md`.

## 0. Summary

- **What is left.** 117 of the 136 templates `main` reaches: 43,254 of 44,997 instructions, 545 of 587 back-edges, 1,409 call sites, 560 allocator call sites. Proved already (19 templates, 1,743 instructions): `Bytecode::new`, the allocator (`allocate_first_fit`, `deallocate`, `__rust_alloc`, `finish_grow`, eight `grow_one`, `do_reserve`, `handle_error`), `halt`, `panic_fmt`, `capacity_overflow`, `drop_glue::<Vec<Vec<Form>>>`. Pilot parts of `ring_switch` (about 215 instructions) and `verify_stacked_opening` (about 190) exist with local, weaker statements and are re-stated in their tracks.
- **Six tracks** by call-graph region, plus the end phase E:

| track | region | functions | instr. | back-edges | calls (allocator) | largest | estimate, agent-hours |
| --- | --- | --- | --- | --- | --- | --- | --- |
| T | memory primitives, hash, transcript, `Vec<E>` runtime, ring switch | 37 (13 panic stubs) | 6,023 | 75 | 142 (38) | `ring_switch` 2,481 | 47 to 91 |
| F | field and multilinear kernels | 20 | 5,915 | 44 | 83 (20) | `eq_kernel` 1,012 | 40 to 90 |
| W | WHIR and the stacked opening | 12 | 7,731 | 73 | 208 (83) | `verify_stacked_opening` 2,127 | 61 to 117 |
| B | bus, `Bytecode::evaluate`, table sumcheck | 17 | 8,241 | 100 | 270 (103) | `verify_bus_balance` 3,601 | 70 to 125 |
| K | Keccak GKR | 11 | 5,916 | 48 | 186 (59) | `keccak::open` 1,900 | 45 to 90 |
| L | layout: forms, flushes, tables, `build_layout` | 16 | 7,443 | 169 | 419 (214) | `tables` 2,823 | 90 to 115 |
| E | `walk`, `main`, two `walk` helpers | 4 | 1,985 | 36 | 101 (43) | `walk` 1,345 | 21 to 30 |

- **Before the tracks:** W0 (running: cut the four declarations over 2M heartbeats, golf) and batch **I**, the interface freeze (section 2): the shared representations, the 31 cross-track contracts, their peaks and drifts, the capture fuzzer. Tracks start when I is reviewed.
- **After the tracks:** E0 to E4 (section 7): `walk`'s and `main`'s contracts, the verdicts at the faithful image over a bound parameter, `CompleteVerdict` re-attached, then the switch.
- **Total: about 450 to 800 agent-hours** (section 8), up to about 850 if the field kernels cost what the risk allows. With six tracks of one to two workers, 100 to 160 hours of wall time, 200 at worst.

## 1. Principles of the plan

1. **Statements before proofs.** Every contract a function's proof calls is a frozen statement before that proof starts. A caller is proved from its callees' frozen contracts as hypotheses, so a track never waits for another track's proof, only for its statement. Bottom-up order (callees first) is the order in which **statements** are frozen and the order in which hypotheses are **discharged** at the image; it is not a barrier between proofs. Within a track, the owner freezes a callee's statement before the wave that proves its callers.
2. **A frozen statement changes only through the lead** (section 2.4): a found defect gets a corrected statement, its users re-pointed in the same commit, and a note in `status.md`. This is C1's discipline (`Rv64mc/Model/Complete/Goals.lean` on `formal/rv64mc-safety`: each track's goal a `def …Goal : Prop`, proved later as a theorem of that type, and taken as a hypothesis by everyone else meanwhile).
3. **Exact functional posts, summary heap posts.** Each function's post is the Model's value, two-sided (`Err` exactly when the Model fails, `WFcommon.md` section 3). The heap post is `HeapPost` at a drift `D` with the live set named (`live' ~ bufs ++ live.diff own`), not the allocator's exact trace. P1's exact traces were needed below `group_by_word`, where eight sort passes composed by summaries overcharge (`heap-framework.md` 5.5); above it nothing compounds that way, and the summary call lemmas (`ContractTH.call`, `ScopedTH.call`) apply. This is the main lever on the allocator-site rate (section 8).
4. **Cut by instructions and by calls.** Parts of 100 to 150 instructions and at most 8 calls (P1's declarations over 2M heartbeats were executor runs with several calls and up to 28 continuations). The "parts" column below is `ceil(instructions / 125)` for functions over 150 instructions; a function with more calls than `8 × parts` gets more parts.
5. **Map before proof** for every function over 500 instructions (`campaign/faithful/maps/<fn>.md`, `p1-bytecode-map.md`'s form: regions by label, cut points, live frame slots at each cut, allocator sites, loops and their invariants' Model shape, every call site with the contract it uses). The map is written in the wave before the proof, beside that wave's small functions.

## 2. Batch I: the interface freeze (before wave 1)

One lead with two or three sub-agents, then two independent reviewers (the statement profile of `implement-review-lifecycle`). Estimate 15 to 25 agent-hours. Deliverables:

### 2.1 Tooling

- `scripts/type-layouts.sh` adapted to `guest/` (owed to F1, `inventory.md`), writing the faithful image's type layouts (field offsets of `Vec`, `Form`, `Flushes`, `Table`, `Layout`, `BusBlock`, `ColumnClaim`, `BusLayout`, `Placement`, `StackWeight`, `RingWeight`, `GluedWeight`, `Subspace`, `Transcript`, `Sponge`, `Proof`, `MerklePath`, `keccak::Claim`, `Summary`) to a generated `Rv64mc/GenF/Layouts.lean`, checked against the pilot's hand-read offsets (`AllocEnv.image`, `BytecodeAtH`).
- `campaign/scripts/sites2.py` takes `GenF` (it globs `Rv64mc/Gen/Tmpl` today); `campaign/faithful/cg.json` (`callgraph.py … GenF`) committed, and `frontier_now.py` reads it and `status.md` (it reads `campaign/cg.json` and `notes/total-status.md` today), so that the lead lists each track's ready functions.
- `contract-fuzz/capture.py`: runs the image on the fixtures (`scripts/input-words.py` on `export-verifier-fixtures-rust.sh`'s honest proofs, and their `--flip` and `--truncate` variants, plus random bit flips of the stream) under `emu_fast.FastEmu`, hooks every entry and return of a named function, and checks a contract's `Pre` at **every dynamic call** (the vacuity check `PROVING.md` item 5 asks for, mechanized), its frame, its heap post (live set from a shadow `llff.py` heap, drift, provenance) and its functional post against a reference: a Python port for leaves (field arithmetic, Keccak), otherwise the Model evaluated on the captured arguments (`RunModel.lean`'s route: the capture writes the arguments as Lean terms, one `lake env lean --run` per batch). It also checks a cut predicate at a program counter, for the maps.
- `status.md` created with every row pre-filled (`WFcommon.md` section 10).
- `CoreH` additions (one rebuild of the faithful tree, `Core/` and `Tactic/` untouched): `ContractTH.toH` and `ScopedTH.toH` (under `Room`, `HeapStop` cannot fire); the exact-stop shape for functions that may panic on inputs meeting `Pre` (`a0 = 2 ∧ (¬ Room ∨ Fail)`, P1's `NewContractT` generalized, with its `toH` under `¬ Fail`) and its call lemma; a call lemma for the plain no-heap `HoldsTH` that hands the caller back its `AllocAt` (`allocAt_keep` packaged). `HoldsTH.of_forall` and `HeapW.mono_own` move from `Alloc/Hyps.lean` to `CoreH` (P1 "Not done").

### 2.2 Shared representations (`Rv64mcFaithful/ProofF/Shared/Repr/`)

Memory predicates, each naming the heap blocks it owns so that a caller can pass them on or free them. Owners maintain them; every track imports them.

| module | predicates | owner | users |
| --- | --- | --- | --- |
| `Vec.lean` | `VecAtH` (header, buffer block, `cap = 0` owns nothing), `EVecAtH`, `KVecAtH`, `U64VecAtH`, `UsizeVecAtH`, `OptEVecAtH` | T | all |
| `Transcript.lean` | `TranscriptAtH` (the `Transcript` struct: sponge state, the proof stream's cursor and the Merkle phases' cursors) related to `Model.TState`; `ProofAtH` (the decoded proof in the heap, as `main` builds it) | T | all but L |
| `Layout.lean` | `FormAtH`, `FormsAtH`, `FlushesAtH`, `TableAtH`, `BusBlockAtH`, `LayoutAtH` against `LayoutRust` (legacy `FormT`, `FlushesFormT`, `Spec/Layout/Repr` as the shapes) | L | B, E |
| `Bus.lean` | `ColumnClaimAtH`, `BusLayoutAtH`, `BusResultAtH` | B | E |
| `Multilinear.lean` | `PlacementAtH`, `StackWeightAtH` (and `Vec<(StackWeight, E)>`) | F | W, B, E |
| `Whir.lean` | `RingWeightAtH`, `GluedWeightAtH`, `SubspaceAtH`, `WhirConfigAtH` | T (`RingWeight`), W (the rest) | W, E |
| `Keccak.lean` | `KeccakClaimAtH`, the openings | K | E |
| `Walk.lean` | `SummaryAtH` | E | E |

`BytecodeAtH`, `ResAt`, `MemberAtH` (`BytecodeNew/Cut.lean`) are frozen already; `Bytecode::evaluate` (B) and `main` (E) read them.

### 2.3 The frozen cross-track contracts (`Rv64mcFaithful/ProofF/Shared/Contracts/<Area>.lean`)

Each is a `def <Name>C (env : EnvH) (p) (i need : Nat) : Prop` in `WFcommon.md` section 2's shapes, with its `Pre`, two-sided `Post`, `Out`, stop, peak `P` and drift `D` (as `Nat` functions of the arguments, `alignSize`-charged), docstring naming the Model function and the owner's future theorem (`<Area>.<Fn>.total_image : <Name>C env (liftProg GenF.fns) GenF.Idx.<…> need` for `need ≥ GenF.Needs.<…>`). Each is fuzzed by `capture.py` (every dynamic call on the fixtures) before the freeze. The three existing hypotheses keep their names and statements.

| contract | function | owner (wave) | consumers | heap |
| --- | --- | --- | --- | --- |
| `MemcpyGH` (exists), `MemcpyH` (derived, exists) | `memcpy` | T1 | B, E, F, K, L, W, `Bytecode::new` | none |
| `MemsetGH` (new: destination in the heap or the caller's stack), `MemsetH` (exists, derived) | `memset` | T1 | E, F, K, L, `Bytecode::new` | none |
| `MemmoveGH` | `memmove` | T1 | L, W | none |
| `MemcmpH` | `memcmp` | T1 | L | none |
| `KeccakFC` | `keccak_f` | T1 | E, L | none |
| `KeccakH` (exists; I checks it at `Transcript::merkle`'s sites and generalizes the output to `DstOk` if a site passes a heap `out`) | `keccak_hash` | T2 | T, `Bytecode::new` | none |
| `DuplexC` | `Sponge::duplex` | T2 | B, K, W | none |
| `GrindCheckC` | `grind_check` | T2 | B, E, K, W | none |
| `NextScalarC` | `next_scalar` | T2 | B | none |
| `SampleC` | `Transcript::sample` | T2 | E, K | none |
| `NextScalarsC` | `next_scalars` | T3 | B, E, K, W | alloc |
| `ConcatVecEC`, `ConcatSliceEC` | `[Vec<E>]::concat`, `[&[E]]::concat` | T3 | B, F, K, W | alloc |
| `FromElemOptEC` | `from_elem<Option<E>>` | T3 | W | alloc |
| `MerkleC` | `Transcript::merkle` | T3 | W | alloc (batch I's census: it returns `Vec<&[K]>`) |
| `SumcheckC` | `sumcheck` | T4 | B, K, W | alloc |
| `ClmulC` | `clmul` | F1 | B, K, L, T, W | none |
| `EMulC`, `EPowC` | `E::mul`, `E::pow` | F1 | B, K, W; B, L | none |
| `PolyEvalC`, `DotC`, `EqEvalC`, `IndexMleC` | `poly_eval`, `dot`, `eq_eval`, `index_mle` | F1 | B, K, T; B, E, K, W; W; B | none |
| `KInvC` | `K::inv` | F2 | W | none |
| `ESumChainC` | `E::sum<Chain>` | F2 | B | consume |
| `StackOffsetsC`, `PowersC`, `EqAboveC` | `stack_offsets`, `powers`, `Placement::eq_above` | F3 | B, L; E, W; B, W | alloc, alloc, scoped |
| `EqKernelC`, `MultilinearEvalEC` | `eq_kernel`, `multilinear_eval<E>` | F4 | B, K; B, K, W | alloc, scoped |
| `AddScaledC` | `Form::add_scaled` | L1 | B | alloc (an owned `Form`) |

Contracts consumed only by `walk` (`build_layout`, `drop<Layout>`, `verify_bus_balance`, `table_sumcheck`, `drop<Vec<ColumnClaim>>`, `verify_keccak`, `drop<Vec<(Vec<E>, Vec<E>)>>`, `verify_stacked_opening`, `read_ood`, `ring_switch`, `drop<RingWeight>`, `Vec<E>::clone`, `from_elem<E>`, `box_new_uninit`, `multilinear_eval<K>`, `extend_desugared`, `drop<Vec<(StackWeight, E)>>`) are frozen by their owners at the start of the wave that proves them, and in any case before E1 starts, under the same review. Their peaks are what E0's budget sums (section 6).

### 2.4 Changing a frozen statement

A worker who finds a frozen statement false or unusable stops using it, writes the counterexample (a `capture.py` run or a kernel-checked concrete run as `DeallocateCex` did) into its defence, and tells the lead. The lead decides the corrected statement, commits it in `Shared/` with every user re-pointed, and records it in `status.md`. A weaker callee post or a stronger callee precondition is a statement change, never a local workaround.

## 3. The tracks

In each table: "callees" marks each callee as proved, in this track, or a frozen contract of the named track; "contract source" is the legacy `Rv64mc/Spec/` module or Model function giving the post (reuse: the Env-free `Post` is imported as is; adapt: re-stated over `EnvH`, `HoldsTH` and the `Shared/Repr` predicates, usually because callees were inlined or a representation changed; new: no legacy contract); "heap" is `none` (no allocator call reachable), `scoped` (frees all it allocates, `ScopedTH`), `alloc` (returns or regrows a block, `ContractTH` with `(P, D)` and provenance) or `consume` (frees blocks it is given, `ContractTH` with `own`, `D = 0`). The heap shape is read from the allocator calls reachable and the Rust signature; batch I's capture fuzz confirms it before the freeze.

### 3.1 Track T: memory primitives, hash, transcript, `Vec<E>` runtime, ring switch

Area modules: `ProofF/Mem/`, `ProofF/Hash/`, `ProofF/Transcript/`, `ProofF/Runtime/`, `ProofF/RingSwitch/` (exists). T sits under every other track; its first two waves discharge the three hypotheses `Bytecode::new` still takes.

**Wave T1 (first wave, 8 items, 927 instructions, 34 back-edges, no allocator site).**
- `memcpy` (the 132-instruction `compiler_builtins` body and the 2-instruction tail): proves `MemcpyGH` as stated in `BytecodeNew/Cut.lean`; `memcpyH_of_G` already gives `MemcpyH`. Loops: the word loop and the byte tails (9 back-edges); legacy `Spec/Runtime/Mem`'s invariants as text. One part.
- `memset` (38 instructions, 3 back-edges): proves the new `MemsetGH` (the destination's doublewords in the heap or in the caller's stack, as `MemcpyGH`'s `DstOk`; every byte outside it and the callee's stack kept), and `MemsetH` from it (`memsetH_of_G`, as `memcpyH_of_G`). `keccak_hash` needs the stack case (P1 "Not done").
- `memmove` (276 + 2, 19 back-edges, three parts cut at its loop heads: the copy runs forward or backward by the ranges' order): `MemmoveGH`, overlapping ranges allowed, the post `memmove`'s byte semantics (every destination byte the source's byte before the call).
- `memcmp` (12, 1): identical template to today's; port the legacy proof to `HoldsTH`.
- `keccak_f` (390, 2; four parts): `KeccakFC` with `Spec/Hash/KeccakF`'s post (`keccakFRust`) reused. Today's template has 391 instructions: retarget the legacy `Proof/Hash/KeccakF*` round-part scripts (`KeccakFT.round_part`) to the new template; the round loop's invariant is the Model's round index.
- The 13 panic stubs: one family proof of `AbortsH` at the image (each calls `panic_fmt` or `halt`, both proved), with the axiom pins.

**Later waves.** T2: `Sponge::duplex`, `keccak_hash` (six parts: `xor_block` is inlined; proves `KeccakH`, then a closure commit `Hash/Closed.lean`: `newContract_image` with no machine hypothesis), `grind_check`, `next_scalar`, `Transcript::sample`. T3: `next_scalars`, the two `concat`s, `Vec<E>::clone`, `from_elem<E>`, `from_elem<Option<E>>`, `box_new_uninit`, `Transcript::merkle` (four parts), `drop<RingWeight>`, `frobenius_8`; and the map of `ring_switch`. T4: `sumcheck` (five parts). T5: `ring_switch` (20 parts, two workers): the pilot's `Entry`, `Err`, `Alloc0`, `Dup0`, `Coef0` re-pointed from the local `GrindH`, `DuplexH`, `DeallocH` and abstract `Tr` to `GrindCheckC`, `DuplexC`, `DeallocSpecTC` and `TranscriptAtH`, re-proved in new modules where the pilot's statements are too weak (as P-A did); the 17 squaring-kernel chunks carry `ringSwitchRust`'s values (the field-kernel risk, section 9).

| wave | function | height | instr. / back-edges | calls (allocator) | callees | contract source | heap | parts |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | `memmove (builtins)` | 0 | 276 / 19 | 0 (0) | none | adapt: `Spec/Runtime/Mem` (`memmove`) | none | 3 |
| 1 | `memcpy (builtins)` | 0 | 132 / 9 | 0 (0) | none | adapt: `Spec/Runtime/Mem`; target `MemcpyGH` (`BytecodeNew/Cut`) | none | 1 |
| 1 | `memset` | 0 | 38 / 3 | 0 (0) | none | adapt: `Spec/Runtime/Mem`; `MemsetGH` new, `MemsetH` derived | none | 1 |
| 1 | `memcmp` | 0 | 12 / 1 | 0 (0) | none | reuse: `Spec/Runtime/Mem` (`memcmp`, identical template) | none | 1 |
| 1 | `memcpy` | 1 | 2 / 0 | 0 (0) | memcpy (builtins) (this track) | reuse: `MemcpyGH` (wrapper: a tail call) | none | 1 |
| 1 | `memmove` | 1 | 2 / 0 | 0 (0) | memmove (builtins) (this track) | reuse: `MemmoveGH` (wrapper) | none | 1 |
| 1 | `keccak_f` | 2 | 390 / 2 | 2 (0) | memcpy (this track); memset (this track) | reuse: `Spec/Hash/KeccakF`, `keccakFRust` | none | 4 |
| 1 | 13 panic stubs (`panic`, `panic_bounds_check`, `slice_index_fail`, `unwrap_failed`, `assert_failed*`, `panic_nounwind_fmt`, `panic_const_div_by_zero`, the alloc-error handlers, `handle_alloc_error`) | 1 to 4 | 75 / 0 | 1 each | `panic_fmt` (proved) or `halt` (proved) | reuse: `AbortsH` (`Alloc/Deallocate/Merge`), one family proof | none | 1 |
| 2 | `keccak_hash` | 3 | 665 / 1 | 5 (0) | keccak_f (this track); memcpy (this track); memset (this track) | adapt: `Spec/Hash/Keccak` (`xor_block` inlined); target `KeccakH` | none | 6 |
| 2 | `Sponge::duplex` | 3 | 70 / 0 | 5 (0) | keccak_f (this track); memcpy (this track); memset (this track) | reuse: `Spec/Transcript/Duplex`, `SpongeRust.duplex` | none | 1 |
| 2 | `grind_check` | 4 | 88 / 0 | 4 (0) | Sponge::duplex (this track) | adapt: `Spec/Transcript/GrindCheck`, `TM.grindCheck` (`grinding_bits` inlined) | none | 1 |
| 2 | `next_scalar` | 4 | 74 / 0 | 3 (0) | Sponge::duplex (this track) | adapt: `Spec/Transcript/NextScalar`, `TM.nextScalar` | none | 1 |
| 2 | `Transcript::sample` | 4 | 19 / 0 | 1 (0) | Sponge::duplex (this track) | adapt: `Spec/Transcript/Sample`, `SpongeRust.sample` | none | 1 |
| 3 | `frobenius_8` | 0 | 123 / 1 | 0 (0) | none | reuse: `Spec/Whir/Frobenius8`, `frobenius8Rust` | none | 1 |
| 3 | `box_new_uninit` | 1 | 24 / 0 | 2 (1) | aff (proved) | adapt: `Spec/Runtime/Boxed` | alloc | 1 |
| 3 | `Vec<E>::clone` | 2 | 43 / 0 | 3 (1) | aff (proved); memcpy (this track) | adapt: `Spec/Runtime/CloneR` | alloc | 1 |
| 3 | `from_elem<Option<E>>` | 3 | 86 / 3 | 3 (1) | aff (proved) | adapt: `Spec/Runtime/FromElemOpt` | alloc | 1 |
| 3 | `from_elem<E>` | 3 | 67 / 1 | 4 (1) | aff (proved); memset (this track) | adapt: `Spec/Runtime/Vec` (zeroed `vec!`) | alloc | 1 |
| 3 | `Transcript::merkle` | 4 | 376 / 9 | 14 (3) | __rust_alloc (proved); aff (proved); dealloc (proved); keccak_f (this track); keccak_hash (this track); memcmp (this track); memcpy (this track); memset (this track) | adapt: `Spec/Transcript/Merkle`, `MerkleR`, `TM.merkle` (`MerklePath::root`, `hash_pair`, `hash_leaf` inlined) | alloc (returns `Vec<&[K]>`; batch I's census) | 4 |
| 3 | `drop<RingWeight>` | 4 | 34 / 0 | 2 (2) | dealloc (proved) | new: the type's buffers (`RingWeightAtH`) | consume | 1 |
| 3 | `next_scalars` | 7 | 195 / 5 | 10 (3) | Sponge::duplex (this track); aff (proved); dealloc (proved); do_reserve (proved) | adapt: `Spec/Transcript/NextScalars`, `TM.nextScalars` | alloc | 2 |
| 3 | `[Vec<E>]::concat` | 7 | 112 / 3 | 7 (3) | aff (proved); do_reserve (proved); memcpy (this track) | adapt: `Spec/Runtime/ConcatVec` | alloc | 1 |
| 3 | `[&[E]]::concat` | 7 | 97 / 4 | 5 (2) | aff (proved); do_reserve (proved); memcpy (this track) | adapt: `Spec/Runtime/ConcatSlice` | alloc | 1 |
| 4 | `sumcheck` | 8 | 542 / 6 | 26 (11) | Sponge::duplex (this track); [Vec<E>]::concat (this track); aff (proved); clmul (frozen, F); dealloc (proved); grind_check (this track); grow_one (proved); next_scalars (this track); poly_eval (frozen, F) | adapt: `Spec/Transcript/Sumcheck`, `SumcheckS`, `TM.sumcheck` (`sumcheck_round_poly` inlined) | alloc | 5 |
| 5 | `ring_switch` | 7 | 2481 / 8 | 33 (8) | Sponge::duplex (this track); aff (proved); clmul (frozen, F); dealloc (proved); do_reserve (proved); frobenius_8 (this track); grind_check (this track); memcpy (this track); poly_eval (frozen, F) | adapt: `Spec/Whir/RingSwitch`, `RingSwitchR`, `ringSwitchRust` (`ring_weight`, `ring_coefficients`, `ring_target`, `ring_psi` inlined); pilot `RsSpec` re-stated | alloc | 20 |

### 3.2 Track F: field and multilinear kernels

Area modules: `ProofF/Field/`, `ProofF/Multilinear/`. F's functions are callees of every other track and mostly allocate nothing; they carry the field-arithmetic risk, so F1 is also the probe that fixes the method for every field kernel in W, B, K and T.

**Wave F1 (first wave, 7 functions, 1,104 instructions, 6 back-edges, no allocator site).**
- `clmul` (273, 0; three parts). Today's `clmul` (156 instructions) calls `clmul_low`, a function of its own; at O3 it is inlined and `clmul` is one straight body. Post: `Spec/Field/Clmul.Post` reused verbatim (`Model.clmul` in `a0`, `a1`; it is Env-free). The legacy proof closes by `rv_auto` then `simp only [Model.clmulLow, classMask_*]; ac_rfl`, because the Model mirrors the Rust's operation order. **The probe:** measure whether `ac_rfl` (or `simp only` with the Model's unfoldings) still closes after the O3 schedule, per part and whole; if not, write the block lemmas of section 9 before F2. Report the measured rate in the defence before F2 starts.
- `E::mul` (75, 0): `Spec/Field/EMul` (`Model.eMul`), three `clmul` calls.
- `poly_eval` (101, 1), `dot` (114, 1), `eq_eval` (110, 1), `index_mle` (204, 1; two parts): `Spec/Multilinear/*`'s posts reused (`polyEvalRust`, `dotRust`, `eqEvalRust`, `indexMleRust`), their slice arguments re-stated over `Shared/Repr/Vec.lean` (the legacy `OwnSlice` lesson: a slice may be empty, on the stack or in the heap).
- `E::pow` (227, 2; two parts): `Spec/Field/EPow` (`Model.ePow`).

**Later waves.** F2: `multilinear_eval<K>` (492 unrolled, four parts), `K::inv` (948, eight parts; the legacy `KInvT` combined a safety `HoldsT` with the partial proof, here one functional proof), `Scaled::mul` (290, three parts), `Scaler::new` (293, allocating; `Scaled::new` inlined: the table only at 256 uses or more, which `multilinear_eval<E>`'s peak needs, section 6), `E::sum<Chain>` (consumes two `IntoIter`). F3: `stack_offsets`, `powers`, `Placement::eq_above`, `Placement::stack_point`, `extend_desugared` (`walk`'s claim loop: geometric growth, section 6), `drop<Vec<(StackWeight, E)>>`. F4: `eq_kernel`, `multilinear_eval<E>` (about nine parts each, the Scaler table's scoped lifetime). F finishes first: its workers then take parts of `verify_bus_balance` (B4) or `GluedWeight::evaluate` (W3), whichever is behind.

| wave | function | height | instr. / back-edges | calls (allocator) | callees | contract source | heap | parts |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | `clmul` | 0 | 273 / 0 | 0 (0) | none | reuse: `Spec/Field/Clmul`, `Model.clmul` (`clmul_low` inlined) | none | 3 |
| 1 | `E::pow` | 1 | 227 / 2 | 3 (0) | clmul (this track) | reuse: `Spec/Field/EPow`, `Model.ePow` | none | 2 |
| 1 | `index_mle` | 1 | 204 / 1 | 5 (0) | clmul (this track) | reuse: `Spec/Multilinear/IndexMle`, `indexMleRust` | none | 2 |
| 1 | `poly_eval` | 1 | 101 / 1 | 3 (0) | clmul (this track) | reuse: `Spec/Multilinear/PolyEval`, `polyEvalRust` | none | 1 |
| 1 | `E::mul` | 1 | 75 / 0 | 3 (0) | clmul (this track) | reuse: `Spec/Field/EMul`, `Model.eMul` | none | 1 |
| 1 | `dot` | 4 | 114 / 1 | 4 (0) | clmul (this track) | reuse: `Spec/Multilinear/Dot`, `dotRust` | none | 1 |
| 1 | `eq_eval` | 4 | 110 / 1 | 4 (0) | clmul (this track) | reuse: `Spec/Multilinear/EqEval`, `eqEvalRust` | none | 1 |
| 2 | `multilinear_eval<K>` | 0 | 492 / 0 | 0 (0) | none | adapt: `Spec/Multilinear/MultilinearEvalK`, `MultilinearEvalKV` (unrolled at O3) | none | 4 |
| 2 | `K::inv` | 1 | 948 / 3 | 8 (0) | clmul (this track) | reuse: `Spec/Field/KInv`, `Model.kInv` | none | 8 |
| 2 | `Scaler::new` | 1 | 293 / 3 | 3 (1) | aff (proved); memset (frozen, T) | adapt: `Spec/Multilinear/Scaler`, `Spec/Field/Scaled` (`Scaled::new` inlined) | alloc | 3 |
| 2 | `Scaled::mul` | 3 | 290 / 0 | 1 (0) | none | adapt: `Spec/Field/Scaled`, `Model.scaledMul` | none | 3 |
| 2 | `E::sum<Chain>` | 4 | 77 / 2 | 2 (2) | dealloc (proved) | adapt: `Spec/Field/ESum`, `Model.eSum` (consumes two `IntoIter`) | consume | 1 |
| 3 | `stack_offsets` | 3 | 137 / 6 | 4 (1) | aff (proved); memset (frozen, T) | adapt: `Spec/Multilinear/StackOffsets`, `stackOffsetsRust` | alloc | 1 |
| 3 | `drop<Vec<(StackWeight, E)>>` | 4 | 102 / 7 | 4 (4) | dealloc (proved) | new: `StackWeightAtH` buffers | consume | 1 |
| 3 | `Placement::eq_above` | 5 | 102 / 1 | 6 (2) | aff (proved); dealloc (proved); eq_eval (this track) | adapt: `Spec/Multilinear/EqAbove`, `PlacementRust.eqAbove` | scoped | 1 |
| 3 | `powers` | 7 | 154 / 2 | 7 (2) | aff (proved); clmul (this track); grow_one (proved) | adapt: `Spec/Field/Powers`, `powersM` | alloc | 2 |
| 3 | `Placement::stack_point` | 8 | 95 / 1 | 5 (2) | [&[E]]::concat (frozen, T); aff (proved); dealloc (proved) | adapt: `Spec/Multilinear/StackPoint`, `PlacementRust.stackPoint` | alloc | 1 |
| 3 | `extend_desugared (walk closure 4)` | 9 | 100 / 3 | 4 (1) | Placement::stack_point (this track); do_reserve (proved); memcpy (frozen, T) | adapt: legacy `Runtime/ExtendDesugared*` contracts; `walkRust`'s claim step | alloc (grows an owned `Vec`) | 1 |
| 4 | `eq_kernel` | 4 | 1012 / 5 | 9 (2) | Scaled::mul (this track); Scaler::new (this track); aff (proved); dealloc (proved); memset (frozen, T) | adapt: `Spec/Multilinear/EqKernel`, `EqKernelR`, `eqKernelRust` | alloc | 9 |
| 4 | `multilinear_eval<E>` | 4 | 1009 / 5 | 8 (3) | Scaled::mul (this track); Scaler::new (this track); aff (proved); dealloc (proved) | adapt: `Spec/Multilinear/MultilinearEvalE`, `multilinearEvalRust` | scoped | 9 |

### 3.3 Track W: WHIR and the stacked opening

Area modules: `ProofF/Whir/`, `ProofF/StackedOpening/` (exists). `verify_whir` (928 instructions today) is inlined into `verify_stacked_opening` at O3, so W's root is a 2,127-instruction function with 128 calls.

**Wave W1 (first wave, 6 functions, 2,181 instructions, 22 back-edges, 19 allocator sites), plus the map of `verify_stacked_opening`.**
- `Subspace::at` (209, 2; two parts) and `subspace_roots` (541, 4; five parts): `Spec/Whir/Subspace` (`SubspaceRust.at`, `subspaceRootsRust`), both allocating through `grow_one`; `subspace_roots` also frees and shifts with `memmove` (`MemmoveGH` frozen).
- `derive_config` (205, 6; two parts, 8 allocator sites): `Spec/Whir/DeriveConfig` (`deriveConfigRust`), its result `WhirConfigAtH`.
- `verify_whir` closure 0 (92, 2): new; the Model's closure in `verifyWhirRust`.
- `sample_queries` (164, 5; two parts): `Spec/Whir/SampleQueriesN` (`sampleQueriesRust`), `DuplexC` frozen.
- `fold_row` (970, 3; eight parts): consumes the `Vec<E>` it is given (`fold_row(mut values: Vec<E>, …)`), `ext_row` inlined; `Spec/Whir/FoldRow`, `FoldRowR` (`foldRowRust`). A field kernel: F1's method applies.
- The map `maps/verify_stacked_opening.md`, which places the pilot's drop region (161 instructions, 12 frees) and `evaluate_basis` loop and says which of their statements survive (`StackedOpening/Defs.lean`'s local `DeallocSpecT` is derived from `DeallocSpecTC` already; `MulSpecT` becomes `EMulC`).

**Order since W2's freeze (track W, commit `ww2`).** W2 first freezes `verify_stacked_opening`'s contract (`VsoC`, `ProofF/Whir/StackedOpening/Contract.lean`), its cuts C0 to C16 with C3a, C3b, C3c, C7a, C10a, the drops `D0` to `D3`, `M`, `X`, `XS`, `XC` (`Cuts.lean`) and its part goals A1 to A22 (`Parts.lean`, A20 folded into the parts whose error paths run through it), together with the callees' final statements `ReadOodC`, `NovelEvalC`, `GluedEvalC` and `Closure1C`. Proofs then go bottom-up: `novel_eval`, `read_ood`, `RingWeight::evaluate`, then W3's `GluedWeight::evaluate` and closure 1. `verify_stacked_opening`'s parts come last.

**Later waves.** W2: `novel_eval` (scoped, `novel_basis` inlined), `read_ood` (returns `(Vec<E>, E)`; called by `walk` too), `RingWeight::evaluate` (1,057, scoped, nine parts). W3: `GluedWeight::evaluate` (1,496, scoped, 12 parts, `induced_weight` inlined), `verify_stacked_opening` closure 1 (`StackWeight::evaluate`). W4: `verify_stacked_opening` (18 parts, at least 128 calls: cut by calls to about 20, two workers), its peak at most 16 MiB (section 6).

| wave | function | height | instr. / back-edges | calls (allocator) | callees | contract source | heap | parts |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | `verify_whir closure 0` | 3 | 92 / 2 | 4 (2) | aff (proved) | new: `verifyWhirRust`'s closure (Model, `Whir.lean`) | alloc | 1 |
| 1 | `fold_row` | 4 | 970 / 3 | 4 (1) | clmul (frozen, F); dealloc (proved) | adapt: `Spec/Whir/FoldRow`, `FoldRowR`, `foldRowRust` (`ext_row` inlined) | consume | 8 |
| 1 | `subspace_roots` | 7 | 541 / 4 | 8 (4) | aff (proved); dealloc (proved); grow_one (proved); memmove (frozen, T) | adapt: `Spec/Whir/Subspace`, `subspaceRootsRust` | alloc | 5 |
| 1 | `Subspace::at` | 7 | 209 / 2 | 5 (2) | aff (proved); clmul (frozen, F); grow_one (proved) | adapt: `Spec/Whir/Subspace`, `SubspaceRust.at` | alloc | 2 |
| 1 | `derive_config` | 7 | 205 / 6 | 9 (8) | aff (proved); dealloc (proved); grow_one (proved) | adapt: `Spec/Whir/DeriveConfig`, `deriveConfigRust` | alloc | 2 |
| 1 | `sample_queries` | 7 | 164 / 5 | 5 (2) | Sponge::duplex (frozen, T); aff (proved); grow_one (proved) | adapt: `Spec/Whir/SampleQueriesN`, `sampleQueriesRust` | alloc | 2 |
| 2 | `RingWeight::evaluate` | 4 | 1057 / 3 | 5 (2) | aff (proved); dealloc (proved); memcpy (frozen, T) | adapt: `Spec/Whir/RingWeight`, `RingWeightRust.evaluate` | scoped | 9 |
| 2 | `read_ood` | 5 | 154 / 5 | 9 (2) | Sponge::duplex (frozen, T); aff (proved); dealloc (proved); grind_check (frozen, T) | adapt: `readOodRust` (Model); legacy `Whir/StackedOpening` parts | alloc | 2 |
| 2 | `novel_eval` | 7 | 520 / 5 | 10 (5) | aff (proved); clmul (frozen, F); dealloc (proved); do_reserve (proved); memcpy (frozen, T) | adapt: `novelEvalRust`, `novelBasisRust` (inlined) | scoped | 5 |
| 3 | `verify_stacked_opening closure 1` | 6 | 196 / 4 | 12 (2) | Placement::eq_above (frozen, F); RingWeight::evaluate (this track); aff (proved); clmul (frozen, F); dealloc (proved); dot (frozen, F); eq_eval (frozen, F) | adapt: `Spec/Whir/StackWeight`, `StackWeightRust.evaluate` | scoped | 2 |
| 3 | `GluedWeight::evaluate` | 8 | 1496 / 5 | 9 (4) | K::inv (frozen, F); Subspace::at (this track); aff (proved); dealloc (proved); eq_eval (frozen, F); subspace_roots (this track) | adapt: `Spec/Whir/GluedWeightEvaluate`, `GluedWeightRust.evaluate` (`induced_weight` inlined) | scoped | 12 |
| 4 | `verify_stacked_opening` | 9 | 2127 / 29 | 128 (49) | E::mul (frozen, F); GluedWeight::evaluate (this track); K::inv (frozen, F); Sponge::duplex (frozen, T); Subspace::at (this track); Transcript::merkle (frozen, T); [&[E]]::concat (frozen, T); aff (proved); clmul (frozen, F); dealloc (proved); derive_config (this track); dot (frozen, F); fold_row (this track); from_elem<Option<E>> (frozen, T); grind_check (frozen, T); grow_one (proved); multilinear_eval<E> (frozen, F); next_scalars (frozen, T); novel_eval (this track); powers (frozen, F); read_ood (this track); sample_queries (this track); subspace_roots (this track); sumcheck (frozen, T); verify_stacked_opening closure 1 (this track); verify_whir closure 0 (this track) | adapt: `Spec/Whir/StackedOpening`, `StackedOpeningR`, `verifyStackedOpeningRust` (`verify_whir` inlined); pilot regions re-stated | alloc | 18 |

### 3.4 Track B: bus, `Bytecode::evaluate`, table sumcheck

Area modules: `ProofF/Bus/`, `ProofF/Bytecode/` (beside `BytecodeNew/`), `ProofF/Layout/FormEval/` for `Form::evaluate`. `verify_gkr_grand_products` is inlined into `verify_bus_balance`, which is the image's largest function (3,601 instructions, 154 calls, 53 allocator sites).

**Wave B1 (first wave, 6 functions, 1,310 instructions, 4 back-edges, 6 allocator sites), plus the map of `verify_bus_balance`.**
- `Form::evaluate` (834, 3; seven parts; no allocation): `formEvaluateRust`, the `E::sum` closures over the monomials inlined; reads `FormAtH` (L's representation, frozen in I). A field kernel.
- `Table::constraints` (186, 0; two parts): `Spec/Layout/Table`, allocating, `ClmulC` frozen.
- `verify_bus_balance` closure 0 (61), `Vec<ColumnClaim>::from([_; 2])` (41), `[usize; 2]::try_map` with closure 1 (121), `from_iter` with closure 5 (67, 1): new contracts over `verifyBusBalanceRust`'s closures, each allocating one buffer; `ColumnClaimAtH` frozen in I.
- The map `maps/verify_bus_balance.md`: regions, the GKR layer loop (inlined `verify_gkr_grand_products`, legacy `Spec/Bus/VerifyGkr` and the C1 `BusCompGoal` shapes), the `add_scaled` side loop, every one of the 154 call sites with its contract.

**Later waves.** B2: `from_elem<Form>`, `from_elem<Vec<Form>>` (nested clones, 7 allocator sites), `bus_layout` (calls `stack_offsets`, F3's contract frozen in I), closure 2, `from_iter` with closure 3, the drops of `Vec<ColumnClaim>`, the `Enumerate` iterator and `BusLayout`. B3, in parallel: `Bytecode::evaluate` (724, scoped, six parts; reads `BytecodeAtH`; the allowance hypothesis `k ≤ 23`, section 6) and `table_sumcheck` (1,573, 24 back-edges, 13 parts). B4: `verify_bus_balance` (29 parts by instructions, about 25 by calls; two to three workers, one of them F's once F4 is done).

| wave | function | height | instr. / back-edges | calls (allocator) | callees | contract source | heap | parts |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | `verify_bus_balance closure 0` | 2 | 61 / 0 | 3 (1) | aff (proved); memcpy (frozen, T) | new: `verifyBusBalanceRust`'s closure (Model, `Bus.lean`) | alloc | 1 |
| 1 | `Vec<ColumnClaim>::from([_; 2])` | 2 | 41 / 0 | 3 (1) | aff (proved); memcpy (frozen, T) | new: `ColumnClaimAtH` | alloc | 1 |
| 1 | `Form::evaluate` | 3 | 834 / 3 | 1 (0) | none | adapt: `formEvaluateRust` (the `E::sum` closures inlined) | none | 7 |
| 1 | `Table::constraints` | 3 | 186 / 0 | 9 (1) | aff (proved); clmul (frozen, F) | adapt: `Spec/Layout/Table` | alloc | 2 |
| 1 | `[usize; 2]::try_map (closure 1)` | 3 | 121 / 0 | 6 (2) | aff (proved); memcpy (frozen, T) | new: `verifyBusBalanceRust`'s closure 1 | alloc | 1 |
| 1 | `from_iter (bus closure 5)` | 3 | 67 / 1 | 3 (1) | aff (proved) | new: `verifyBusBalanceRust`'s closure 5 | alloc | 1 |
| 2 | `from_elem<Form>` | 2 | 200 / 4 | 8 (5) | aff (proved); memcpy (frozen, T) | adapt: legacy `FromElemVecFormT` shape; `FormAtH` | alloc | 2 |
| 2 | `from_elem<Vec<Form>>` | 4 | 276 / 12 | 9 (7) | aff (proved); dealloc (proved); memcpy (frozen, T) | adapt: legacy `FromElemVecFormT`; `FormsAtH` | alloc | 3 |
| 2 | `bus_layout` | 4 | 186 / 6 | 11 (5) | aff (proved); dealloc (proved); memcpy (frozen, T); stack_offsets (frozen, F) | adapt: `busLayoutRust` (`Spec/Bus/Repr`) | alloc | 2 |
| 2 | `drop<Vec<ColumnClaim>>` | 4 | 57 / 2 | 2 (2) | dealloc (proved) | new: `ColumnClaimAtH` buffers | consume | 1 |
| 2 | `drop<Enumerate<IntoIter<.., 3>>>` | 4 | 44 / 2 | 1 (1) | dealloc (proved) | new: the three `Vec<E>` of the iterator | consume | 1 |
| 2 | `drop<BusLayout>` | 4 | 34 / 0 | 2 (2) | dealloc (proved) | new: `BusLayoutAtH` buffers | consume | 1 |
| 2 | `verify_bus_balance closure 2` | 5 | 167 / 0 | 10 (1) | aff (proved); dot (frozen, F) | new: `verifyBusBalanceRust`'s closure 2 | alloc | 2 |
| 2 | `from_iter (bus closure 3)` | 6 | 69 / 1 | 4 (1) | Placement::eq_above (frozen, F); aff (proved) | new: `verifyBusBalanceRust`'s closure 3 | alloc | 1 |
| 3 | `Bytecode::evaluate` | 5 | 724 / 7 | 8 (2) | clmul (frozen, F); dealloc (proved); eq_kernel (frozen, F) | adapt: `Spec/Bytecode/Evaluate`, `evaluateRust`; reads `BytecodeAtH` (P1) | scoped | 6 |
| 3 | `table_sumcheck` | 9 | 1573 / 24 | 36 (18) | Form::evaluate (this track); Table::constraints (this track); aff (proved); clmul (frozen, F); dealloc (proved); dot (frozen, F); grow_one (proved); memcpy (frozen, T); next_scalars (frozen, T); sumcheck (frozen, T) | adapt: `Spec/Bus/TableSumcheck`, `tableSumcheckRust` | alloc | 13 |
| 4 | `verify_bus_balance` | 9 | 3601 / 38 | 154 (53) | Bytecode::evaluate (this track); E::mul (frozen, F); E::pow (frozen, F); E::sum<Chain> (frozen, F); Form::add_scaled (frozen, L); Form::evaluate (this track); Sponge::duplex (frozen, T); Vec<ColumnClaim>::from([_; 2]) (this track); [&[E]]::concat (frozen, T); [Vec<E>]::concat (frozen, T); [usize; 2]::try_map (closure 1) (this track); __rust_alloc (proved); aff (proved); bus_layout (this track); clmul (frozen, F); dealloc (proved); do_reserve (proved); dot (frozen, F); drop<BusLayout> (this track); drop<Enumerate<IntoIter<.., 3>>> (this track); drop<Vec<ColumnClaim>> (this track); eq_kernel (frozen, F); from_elem<Form> (this track); from_elem<Vec<Form>> (this track); from_iter (bus closure 3) (this track); from_iter (bus closure 5) (this track); grind_check (frozen, T); grow_one (proved); index_mle (frozen, F); memcpy (frozen, T); multilinear_eval<E> (frozen, F); next_scalar (frozen, T); next_scalars (frozen, T); poly_eval (frozen, F); sumcheck (frozen, T); verify_bus_balance closure 0 (this track); verify_bus_balance closure 2 (this track) | adapt: `Spec/Bus/VerifyBusBalance`, `VerifyGkr`, `BusR`, `verifyBusBalanceRust` (`verify_gkr_grand_products` inlined) | alloc | 29 |

### 3.5 Track K: Keccak GKR

Area modules: `ProofF/Keccak/`. Three large functions over shared small closures; `keccak::open` and `verify_layer` are independent of each other, so K runs two workers in K2.

**Wave K1 (first wave, 8 functions, 921 instructions, 12 back-edges, 8 allocator sites), plus the maps of `keccak::open` and `verify_layer`.**
- `KeccakShape::segments` (32, 0) and `Zip<Chunks, Iter>::new` (28, 0): new, no heap; small closed forms.
- `try_from_fn` with `verify_layer`'s closure 4 (228, 1; two parts; 25 `E` values on the stack, `clmul` and `memcpy`): `verifyLayerRust`'s closure, no heap.
- `from_iter` with `verify_layer`'s closure 5 (181, 2; two parts): allocating a `Vec<E>`.
- `linear_transpose<E>` (203, 5; two parts): `Spec/Keccak/LinearTranspose` (`linearTransposeRust`), allocating; `MemsetGH` frozen.
- `E::sum` with `verify_layer`'s closure 3 (136, 2): `dot` and `clmul` frozen, no heap.
- `drop<keccak::Claim>` (45) and `drop<Vec<(Vec<E>, Vec<E>)>>` (68, 2; called by `walk`): consume, `D = 0`, on `drop_glue::<Vec<Vec<Form>>>`'s proof shape.

**Later waves.** K2, two workers, on the maps K1 wrote (`maps/verify-layer.md`, `maps/keccak-open.md`): `verify_layer` (1,850, 14 back-edges, 66 calls; 19 parts, plus 14 diamond lemmas for its 14 mask tests unrolled into branches on a symbolic value, and 3 small loop inductions; `instance_weights` is inlined here, labels 575 to 1184) and `keccak::open` (1,900, 5; 19 parts; it inlines two `E` products, not `instance_weights`). Both inline their own `segments()`, which differs from the Model above `depth = 24`, so both contracts need `depth ≤ 24`; `verify_layer` also needs `|mu| = 16` (`KeccakSized` alone is not enough); the callers' contracts must supply them. Neither bound comes from `verify_keccak`'s `[segments() - 1]` (it gives no lower bound, and `verify_layer`'s `step < depth` at `step = 0` needs `0 < depth`): both come from `walk`, whose `layout::keccak_shape` sets `depth = KECCAK_DEPTH = 12`, so `verify_keccak`'s `Pre` (K3) carries `0 < depth ≤ 24` (or `depth = 12`), discharged by track E. `verify_layer`'s result slot must be on the caller's stack, since it passes `result + 0x30` to `linear_transpose`, whose `SlotOk` is stack-only (review of K1, R1-7). K3: `verify_keccak` (1,245, 17 back-edges, 71 calls; 10 parts), its peak within `verify_execution`'s allowance.

| wave | function | height | instr. / back-edges | calls (allocator) | callees | contract source | heap | parts |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | `KeccakShape::segments` | 0 | 32 / 0 | 0 (0) | none | new: `KeccakShape` (Model, `KeccakGkr.lean`) | none | 1 |
| 1 | `try_from_fn (verify_layer closure 4)` | 3 | 228 / 1 | 10 (0) | clmul (frozen, F); memcpy (frozen, T) | adapt: `verifyLayerRust`'s closure 4 (`Spec/Keccak/VerifyLayer`) | none | 2 |
| 1 | `from_iter (verify_layer closure 5)` | 3 | 181 / 2 | 8 (1) | aff (proved); clmul (frozen, F) | adapt: `verifyLayerRust`'s closure 5 | alloc | 2 |
| 1 | `Zip<Chunks, Iter>::new` | 3 | 28 / 0 | 1 (0) | none | new: core: `Zip` fields | none | 1 |
| 1 | `linear_transpose<E>` | 4 | 203 / 5 | 6 (1) | aff (proved); memset (frozen, T) | adapt: `Spec/Keccak/LinearTranspose`, `linearTransposeRust` | alloc | 2 |
| 1 | `drop<Vec<(Vec<E>, Vec<E>)>>` | 4 | 68 / 2 | 3 (3) | dealloc (proved) | new: the pairs' buffers | consume | 1 |
| 1 | `drop<keccak::Claim>` | 4 | 45 / 0 | 3 (3) | dealloc (proved) | new: `KeccakClaimAtH` buffers | consume | 1 |
| 1 | `E::sum (verify_layer closure 3)` | 5 | 136 / 2 | 4 (0) | clmul (frozen, F); dot (frozen, F) | adapt: `verifyLayerRust`'s closure 3 (`Spec/Field/ESum`) | none | 1 |
| 2 | `keccak::open` | 9 | 1900 / 5 | 14 (5) | aff (proved); dealloc (proved); eq_kernel (frozen, F); memcpy (frozen, T); memset (frozen, T); sumcheck (frozen, T) | adapt: `Spec/Keccak/Open`, `openRust` (two `E` products inlined; `depth ≤ 24`) | alloc | 19 |
| 2 | `verify_layer` | 9 | 1850 / 14 | 66 (19) | E::mul (frozen, F); E::sum (verify_layer closure 3) (this track); Sponge::duplex (frozen, T); Transcript::sample (frozen, T); Zip<Chunks, Iter>::new (this track); aff (proved); clmul (frozen, F); dealloc (proved); eq_kernel (frozen, F); from_iter (verify_layer closure 5) (this track); grind_check (frozen, T); linear_transpose<E> (this track); next_scalars (frozen, T); poly_eval (frozen, F); sumcheck (frozen, T); try_from_fn (verify_layer closure 4) (this track) | adapt: `Spec/Keccak/VerifyLayer`, `verifyLayerRust` (`instance_weights` inlined; `depth ≤ 24`, `\|mu\| = 16`) | alloc | 19, and 14 diamond lemmas |
| 3 | `verify_keccak` | 10 | 1245 / 17 | 71 (27) | E::mul (frozen, F); KeccakShape::segments (this track); Sponge::duplex (frozen, T); [&[E]]::concat (frozen, T); aff (proved); clmul (frozen, F); dealloc (proved); dot (frozen, F); drop<keccak::Claim> (this track); eq_kernel (frozen, F); grind_check (frozen, T); keccak::open (this track); memcpy (frozen, T); multilinear_eval<E> (frozen, F); next_scalars (frozen, T); sumcheck (frozen, T); verify_layer (this track) | adapt: `Spec/Keccak/VerifyKeccak`, `verifyKeccakRust` | alloc | 10 |

### 3.6 Track L: layout

Area modules: `ProofF/Layout/`, `ProofF/Drop/` (exists). L is the densest track in allocator sites (214 of the 560 left, in 17% of the instructions) and the deepest chain (`Flushes::counted` at height 9 to `build_layout` at 14). Its posts are `LayoutRust`'s values over `FormAtH`/`FlushesAtH`; a `Flushes` method takes `&mut self` and pushes, so most contracts own the `Flushes` they grow.

**Wave L1 (first wave, 7 functions, 922 instructions, 26 back-edges, 18 allocator sites), plus the map of `tables`.**
- `col` (68, 0) and `prod` (78, 0): `colRust`, `prodRust` (legacy `FormT`), each allocating one monomial buffer, calling `E::pow` (F1's `EPowC`). Freeze `ColC`, `ProdC` (track-internal).
- `Form::add_scaled` (325, 12; three parts): `addScaledRust`; owns the `Form` it extends, regrows its monomial vector (`grow_one`), shifts with `memmove`, compares with `memcmp`. Its drift and peak with **geometric** growth (capacity at most twice the final size, section 6), not the legacy quadratic `asB`. Proves the frozen `AddScaledC` that B4 uses.
- `Vec<Form>::spec_extend` (146, 6) and `[&[Form]]::concat` (87, 0): legacy runtime shapes over `FormsAtH`.
- `drop<Vec<BusBlock>>` (122, 6): the same size and back-edges as the proved `drop<Vec<Vec<Form>>>`; check template equality up to constants first (as `GrowOneTmpl` did for the eight `grow_one`) and reuse the proof.
- `drop<Layout>` (96, 2): calls both drops; `LayoutAtH`'s blocks all owned, `D = 0`.

**Later waves.** L2: `Flushes::state_derived`, `flushes_keccak` closure 3, `Flushes::counted`, `Flushes::memory`, `Flushes::memory_cols`, `Flushes::bytecode` (17 allocator sites). L3, in parallel: `flushes_arith` (883, 18 back-edges, 31 allocator sites; `flushes_deref`, `flushes_jump`, `flushes_set` inlined) and `build_layout` (1,448, 54 back-edges, 12 parts; `tables` as the frozen hypothesis; its peak at most 4 MB with geometric growth, section 6). L4: `tables` (2,823, 37 back-edges, 182 calls, 81 allocator sites; 23 parts, two to three workers). Repeated "push a `Form`" sequences in `tables` and `flushes_arith` get one shared site macro (`PROVING.md`'s `local macro` with `hygiene false`), written in L2 where the pattern first recurs.

| wave | function | height | instr. / back-edges | calls (allocator) | callees | contract source | heap | parts |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | `prod` | 2 | 78 / 0 | 4 (2) | E::pow (frozen, F); aff (proved) | adapt: `prodRust` (`Spec/Layout/Basic`, `FormT`) | alloc | 1 |
| 1 | `col` | 2 | 68 / 0 | 4 (2) | E::pow (frozen, F); aff (proved) | adapt: `colRust` (`Spec/Layout/Basic`, `FormT`) | alloc | 1 |
| 1 | `drop<Vec<BusBlock>>` | 4 | 122 / 6 | 4 (4) | dealloc (proved) | adapt: same shape as the proved `drop<Vec<Vec<Form>>>` | consume | 1 |
| 1 | `drop<Layout>` | 5 | 96 / 2 | 9 (4) | dealloc (proved); drop<Vec<BusBlock>> (this track); drop<Vec<Vec<Form>>> (proved) | adapt: `LayoutAtH` buffers; calls the two proved or wave-1 drops | consume | 1 |
| 1 | `Form::add_scaled` | 7 | 325 / 12 | 12 (2) | aff (proved); clmul (frozen, F); grow_one (proved); memcmp (frozen, T); memcpy (frozen, T); memmove (frozen, T) | adapt: `addScaledRust` (`Spec/Layout/Term`) | alloc (regrows an owned `Form`) | 3 |
| 1 | `Vec<Form>::spec_extend` | 7 | 146 / 6 | 5 (3) | aff (proved); do_reserve (proved); memcpy (frozen, T) | adapt: legacy `Runtime/SpecExtend` contract; `FormsAtH` | alloc (regrows an owned `Vec`) | 1 |
| 1 | `[&[Form]]::concat` | 8 | 87 / 0 | 6 (1) | Vec<Form>::spec_extend (this track); aff (proved) | adapt: `Spec/Runtime/ConcatSlice` shape over `Form` | alloc | 1 |
| 2 | `Flushes::state_derived` | 7 | 168 / 2 | 9 (6) | aff (proved); col (this track); grow_one (proved) | adapt: `Flushes` (`Spec/Layout/Repr`), `stateDerivedRust` step of `flushesArithRust` | alloc (pushes to an owned `Flushes`) | 2 |
| 2 | `flushes_keccak closure 3` | 8 | 322 / 8 | 14 (7) | Form::add_scaled (this track); aff (proved); col (this track); dealloc (proved); prod (this track) | new: `flushesKeccakRust`'s closure 3 | alloc | 3 |
| 2 | `Flushes::counted` | 9 | 183 / 6 | 9 (6) | [&[Form]]::concat (this track); col (this track); dealloc (proved); grow_one (proved) | adapt: `Flushes::counted` step (`Spec/Layout/Repr`) | alloc (owned `Flushes`) | 2 |
| 2 | `Flushes::bytecode` | 10 | 392 / 12 | 25 (17) | E::pow (frozen, F); Flushes::counted (this track); Vec<Form>::spec_extend (this track); aff (proved); col (this track); dealloc (proved) | adapt: `Flushes::bytecode` step | alloc (owned `Flushes`) | 4 |
| 2 | `Flushes::memory` | 10 | 129 / 2 | 8 (5) | Flushes::counted (this track); aff (proved); col (this track); dealloc (proved) | adapt: `Flushes::memory` step | alloc (owned `Flushes`) | 1 |
| 2 | `Flushes::memory_cols` | 11 | 173 / 4 | 9 (5) | Flushes::memory (this track); aff (proved); col (this track); dealloc (proved) | adapt: `Flushes::memory_cols` step | alloc (owned `Flushes`) | 2 |
| 3 | `flushes_arith` | 12 | 883 / 18 | 57 (31) | E::pow (frozen, F); Flushes::bytecode (this track); Flushes::memory (this track); Flushes::memory_cols (this track); Flushes::state_derived (this track); Form::add_scaled (this track); aff (proved); col (this track); dealloc (proved); prod (this track) | adapt: `flushesArithRust` (`flushes_deref`, `flushes_jump`, `flushes_set` inlined) | alloc | 8 |
| 3 | `build_layout` | 14 | 1448 / 54 | 62 (38) | __rust_alloc (proved); aff (proved); dealloc (proved); do_reserve (proved); drop<Vec<BusBlock>> (this track); drop<Vec<Vec<Form>>> (proved); memcpy (frozen, T); memset (frozen, T); stack_offsets (frozen, F); tables (this track) | adapt: `Spec/Layout/BuildLayout`, `BuildLayoutR`, `buildLayoutRust` | alloc | 12 |
| 4 | `tables` | 13 | 2823 / 37 | 182 (81) | E::pow (frozen, F); Flushes::bytecode (this track); Flushes::counted (this track); Flushes::memory (this track); Flushes::memory_cols (this track); Flushes::state_derived (this track); Form::add_scaled (this track); aff (proved); col (this track); dealloc (proved); flushes_arith (this track); flushes_keccak closure 3 (this track); keccak_f (frozen, T); memset (frozen, T); prod (this track) | adapt: `tablesRust` (`flushes_keccak` partly inlined) | alloc | 23 |

## 4. Where `MemcpyGH`, `MemsetH` and `KeccakH` get proved

`newContract_image` (`BytecodeNew/Total.lean`) takes exactly these three, each fuzzed, none proved.

| hypothesis | proved in | by | then |
| --- | --- | --- | --- |
| `MemcpyGH` | T1 | `memcpy`'s template (the 2-instruction tail into the 132-instruction body), over the statement in `BytecodeNew/Cut.lean` unchanged | `MemcpyH` follows by the existing `memcpyH_of_G` |
| `MemsetH` | T1 | the new `MemsetGH` (heap or caller's stack, every byte outside the destination and the callee's stack kept) proved on `memset`'s 38 instructions; `MemsetH` derived as `memsetH_of_G` | `keccak_hash` (T2) uses the stack case |
| `KeccakH` | T2 | `keccak_hash`'s 665 instructions, from `KeccakFC` (T1), `MemcpyGH`, `MemsetGH`; if batch I found a heap `out` at `Transcript::merkle`'s sites, the generalized `KeccakGH` and `KeccakH` derived from it | the closure commit `BytecodeNew/Closed.lean`: `newContract_image`, `newContractT_image`, `newContractTH_image` with only `hae`, `htag0`, `htag1` |

The allocator closure `alloc_image_m` likewise loses its `MemcpyH` premise in T1.

## 5. Schedule and dependencies

```
W0 (running) --+
               +-- I (freeze, review) --+-- T1 -- T2 -- T3 -- T4 -- T5
                                        +-- F1 -- F2 -- F3 -- F4 -- (help B4, W3)
                                        +-- W1 -- W2 -- W3 -- W4
                                        +-- B1 -- B2 -- B3 -- B4
                                        +-- K1 -- K2 -- K3
                                        +-- L1 -- L2 -- L3 -- L4
                                        +-- E0 ------------------ E1 -- E2 -- E3 -- E4
```

- A track's wave N+1 starts when wave N's review is clean (or its open findings are only nits) and the wave is merged into `formal/rv64mc-faithful`. Waves of different tracks never wait on each other: every cross-track callee is a frozen statement from I (or from its owner's earlier wave, for `walk`-only contracts).
- **Discharge order.** A function's `total_image` theorem takes its cross-track callees' contracts as hypotheses until their owners' image theorems land; a closure commit per wave (the lead's, at merge) plugs every newly proved callee into its users' image theorems, and `status.md`'s "open hypotheses" column shrinks. The last closure, after E2, leaves only environment facts.
- E1 (`walk`) starts when its callees' contracts are frozen (after T5's, W4's, B4's, K3's and L3's freezes), not when they are proved; `walk`'s parts are proved over the frozen hypotheses.
- Each track runs one or two workers at a time (the big functions' parts split between two or three in their waves). Host limits: `WFcommon.md` section 8.

## 6. The `verify_execution` allowance, re-derived down to 64 MiB

`heap-framework.md` section 4 sets `verifyBound = 64 MiB` (`Heap/Budget.lean`), audited at 2.54 MB of allocations over 23,000 shapes, and lists today's allowances and the proposed ones (`wB = 973,907,216` today; 63.91 MB proposed). In phase P there is nothing to edit in the legacy `WalkB` modules: each function's peak `P` and drift `D` are part of its new contract, so the re-derivation is that each owner states its `P` at the proposed allowance and proves it there, and E sums them.

| allowance (today's module) | proposed | faithful function, owner | how |
| --- | --- | --- | --- |
| `cS1`, `cS2`, `cS3`, `cS9` (`WalkB/Defs`): `walk`'s own buffers | 0.13 MB | `walk`, E | as today |
| `cP45`, `build_layout` (`BuildLayoutBudB`: `plB`, `hB`) | `2^22 = 4,194,304` bytes (`buildLayoutP`, the frozen contract's constant, which E0 sums) | `build_layout`, L | geometric growth (capacity at most `2 nK`, `nK = 158`), not a full regrowth per push |
| `cA`, `verify_gkr_grand_products` (`GkrB/Defs`: `bSe`) | 4 MB | `verify_bus_balance`, B; `multilinear_eval<E>`'s `P`, F | `multilinear_eval<E>` on 4 elements builds no `Scaled` table (`Scaler` builds one only at 256 uses or more): F4's `P` states it, `bSe = alignSize (64 * 4) + 160` |
| `cB`, bytecode share (`EvaluateB`: `evBudget`) | 4 MB | `Bytecode::evaluate`, B; `eq_kernel`'s `P`, F | the hypothesis `k ≤ 23` (from `main`, E2: `16 * 2^k ≤ 2^23` words within an input below `2^24`), 16 bytes an `E`, `Scaled` tables only at 256 uses or more |
| `cS` × 3, the `add_scaled` side loop (`AddScaledBG`, `AddScaledBudgetB`: `asB`, `insCharge`) | 2 MB each | `Form::add_scaled`, L; the loop in `verify_bus_balance`, B | geometric growth of each `Form`'s monomial vector (at most twice 81 and 258 monomials) |
| `cS4` to `cS7`: `table_sumcheck`, the claims, `verify_keccak`, `ring_switch` | 27 MB together | B, E, K, T | as today (loose but fitting) |
| `cS8`, `extend_desugared` (`ExtendDesugaredB/Defs`: `gSum`) | 2 MB | `extend_desugared`, F | `do_reserve` doubles: at most `2 × 48 × c` plus `osMax` per claim |
| `cP66`, `verify_stacked_opening` | 16 MiB | W | as today |

Rules for every `P` and `D`:
- **Charge `alignSize`** (at least 16, a multiple of 8) for every allocation; the bump allocator's raw sizes undercount under llff by up to 15 bytes each (`heap-framework.md` 4.3).
- **A function of the arguments, not a closed constant sum**, with a lemma `<fn>P_le : <the shape checks walk makes before the call> → <fn>P args ≤ <allowance>` proved by small lemmas over variables (`PROVING.md`'s closed-sum pitfalls: `omega` and the kernel hit maximum recursion on closed budget atoms).
- **E sums them** (E0 states, E1 proves): `walkP`, the peak of `walk` as the sum of its own buffers and its callees' allowances in program order (a callee's `D` stays live under the next call, its transient `P - D` does not), and `walkP_le : walkP ≤ verifyBound`. `main`'s `Room` for `walk` comes from `room_le_heap` (`roomBound` already charges `verifyBound` once).
- Estimate 10 to 20 agent-hours beyond the functions' own proofs: the `P_le` lemmas (one per allowance row, in its owner's track) and E's sum.

## 7. The end phases

### 7.0 Track E's functions

| wave | function | height | instr. / back-edges | calls (allocator) | callees | contract source | heap | parts |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | `Zip<IntoIter<usize, 2>, ..>::next` | 0 | 27 / 0 | 0 (0) | none | new: core: `Zip` of two array iterators | none | 1 |
| 1 | `Iter<Table>::fold (walk closure 2)` | 3 | 32 / 1 | 1 (0) | none | new: `walkRust`'s column count (`countColumnsRust` sum) | none | 1 |
| 1 | `walk` | 15 | 1345 / 18 | 81 (28) | Iter<Table>::fold (walk closure 2) (this track); Transcript::sample (frozen, T); Vec<E>::clone (frozen, T); Zip<IntoIter<usize, 2>, ..>::next (this track); aff (proved); box_new_uninit (frozen, T); build_layout (frozen, L); dealloc (proved); do_reserve (proved); dot (frozen, F); drop<Layout> (frozen, L); drop<RingWeight> (frozen, T); drop<Vec<(StackWeight, E)>> (frozen, F); drop<Vec<(Vec<E>, Vec<E>)>> (frozen, K); drop<Vec<ColumnClaim>> (frozen, B); drop<Vec<Vec<Form>>> (proved); extend_desugared (walk closure 4) (frozen, F); from_elem<E> (frozen, T); grind_check (frozen, T); grow_one (proved); keccak_f (frozen, T); memcpy (frozen, T); memset (frozen, T); multilinear_eval<K> (frozen, F); next_scalars (frozen, T); powers (frozen, F); read_ood (frozen, W); ring_switch (frozen, T); table_sumcheck (frozen, B); verify_bus_balance (frozen, B); verify_keccak (frozen, K); verify_stacked_opening (frozen, W) | adapt: `Spec/Walk/ExecutionC` (`PostC`, two-sided), `walkRust`, `verifyExecutionRust` | alloc | 11 |
| 2 | `main` | 16 | 581 / 17 | 19 (15) | Bytecode::new (proved); aff (proved); dealloc (proved); walk (this track) | adapt: `Final/MainSpec*` posts; `MainDecodeSpecT` (P0); `mainVerdictRust` | alloc | 5 |

- **E0, after I, in parallel with the waves (5 to 10 agent-hours).** `maps/walk.md` and `maps/main.md`; `walk`'s contract statement `WalkC` (a `ContractH` under `Room` at `walkP`: `main` enters `walk` only on a decodable input, where `room_le_heap` gives that room, so the total form would add nothing a verdict uses; the post two-sided on `verifyExecutionRust`: `Ok` with `SummaryAtH` exactly where it returns `some`, `Spec/Walk/ExecutionC.PostC`'s content, and the stop exact); `main`'s contract statement `MainC` (`MainDecodeSpecT`'s stop: `HeapStop` at `decodeP` or `InputStop`; the return's `a0` equal to `mainVerdictRust`'s verdict on a decodable input); the `walkP` sum over the frozen `P`s (proved once the owners' `P_le` lemmas land); `NewPre` at `main`'s `Bytecode::new` call site (`0x8002b880`) re-read.
- **E1: `walk` (1,345 instructions, 18 back-edges, 81 calls, 28 allocator sites; 11 parts)** and its two helpers (`Zip<IntoIter<usize, 2>, …>::next`, `Iter<Table>::fold` with `walk`'s closure 2). Over every callee's frozen contract; the two-sided post from the start (`W8common.md`: a `walk` proof targets the two-sided posts). 20 to 30 agent-hours with the helpers.
- **E2: `main` (581, 17; five parts).** Composes P0's decoding statement (`Main/DecodeStmt.lean`: `MainDecodeSpecT`, `room_decodeP`, `room_new`, `not_heapStop`), `newContract_image` and `WalkC`; discharges `k ≤ 23` for `Bytecode::evaluate`'s allowance; proves `MainC` at the image.
- **E3: the verdicts at the faithful image (15 to 30 agent-hours).** Over a bound parameter `W ≤ 2^24` in place of `maxInputWords`, so that E4 only instantiates it:
  - the environment at the image, `envF : EnvH` (`AllocEnv.image`, P1's `envT` extended with every static word a callee reads: the Keccak tables, TAG, the constants `clmul` now inlines), its facts by kernel checks as `Final/EnvFacts.lean` does;
  - `_start` (identical template) and the `Start`/`StartT` link over `HoldsTH`;
  - `SafeVerdict` and `BoolVerdict` from `MainC` (`Final/Headline.lean`'s derivations re-stated over `EnvH`; `MainDecodeSpecT.stopB` already links the stop to `BoolVerdict`'s `v = 2 ∧ decodeInput words = none`);
  - `CompleteVerdict` re-attached: `ModelComplete` and `Model.trackGoals` (`Final/CompleteImage.lean`) are unchanged and reused; `MainC`'s two-sided post and the absence of a stop on decodable inputs (`room_le_heap`, every callee's stop exact) give `rv64_completeVerdict` at the faithful image, as `rv64_completeVerdict_of_goals` does today.
- **E4: the switch (5 to 10 agent-hours, trusted, last).** `EndStatement.lean`: `maxInputWords := 2^24` and the docstrings that name `2^16` words, 512 KiB, `2^11` instructions and the image bullet (`scope-faithful-image.md` 4.4); the faithful image becomes `Rv64mc.Gen` and `image` (`scripts/regen.sh` writes `guest/`'s lift into `Rv64mc/Gen`, `GenF` and the legacy `Gen`, `Proof`, `Table` and the legacy-only `Final` modules deleted; they stay in history); `image.sha256` takes `imageF.sha256`'s hash; `ImageOfElf.lean` checked; `guest/ADAPTATIONS.md`, `type-layouts.sh`'s legacy form and `guest-legacy/` dropped; then one full `LEAN_ABORT_ON_PANIC=1 lake build` and the three headline theorems' axiom pins. A statement diff of `EndStatement.lean` shows only the constant and the docstrings.

## 8. Estimate, and what changes the 400 to 700 agent-hour projection

**Per track** (agent-hours, including review and fix rounds at 5 to 25%): low end P1's class method (straight code 3.5 lines an instruction and interface 2.7; 150 lines an allocator site; 300 lines a natural loop, at `Bytecode::new`'s 0.6 loops a back-edge; 21 lines an agent-minute), high end P1's uniform 15.3 lines an instruction.

| item | low | high |
| --- | --- | --- |
| T | 47 | 91 |
| F | 40 | 90 |
| W | 61 | 117 |
| B | 70 | 125 |
| K | 45 | 90 |
| L | 90 | 115 |
| E1, E2 (`walk`, `main`, helpers) | 21 | 30 |
| I (freeze, tooling, capture fuzz) | 15 | 25 |
| E0, E3, E4 | 25 | 50 |
| allowance (`P_le` lemmas, `walkP`) | 10 | 20 |
| field-kernel risk (section 9) | 20 | 60 |
| **total** | **about 445** | **about 815** |

**What changes the projection, against `pilot-costs.md`'s 400 to 700:**
- **Lower: `Bytecode::new` is done.** 1,743 instructions and its 22 allocator sites are out of the count (about 4%).
- **Higher: what the projection left out.** Batch I, the end phases E0 to E4 (the `Final` layer re-stated over `EnvH`, `CompleteVerdict` re-attached, the switch) and the allowance were outside the 400 to 700; together 70 to 125 agent-hours.
- **Higher: allocator sites are unevenly spread.** L holds 214 of the 560 sites in 17% of the instructions (`tables` 81, `build_layout` 38, `flushes_arith` 31), so the class method puts L at the uniform rate, and L is the longest track.
- **Lower, if principle 3 holds: summary heap posts.** P1's 90 to 360 lines a site (median 150) came from exact traces; with `alloc_site` and the summary call lemmas the pilot measured 7 lines a site with a macro. At 60 lines a site the 560 sites cost about 40 agent-hours less than above. It is not measured: the first waves (T3, W1, B1, L1) measure it, and the lead re-projects after them.
- **Higher: calls per instruction.** The large functions have 1,409 call sites left; the executor's cost grows with the calls in a run, so they are cut by calls as well, which adds parts (and their frame-slot invariants) beyond `ceil(instructions / 125)`.
- **Unknown: the field kernels** (section 9): about 12,000 instructions of straight `K` and `E` arithmetic whose functional values P1 never measured.
- **Lower: specs carry over.** 85 of the 104 named functions have a legacy `Spec/` post or Model function (14 reused as is, 71 adapted), and the 13 panic stubs reuse `AbortsH`; 19 contracts (closures, iterators, drops) are new.

**Wall time.** Six tracks of one or two workers: the longest tracks (L, B) take about 55 to 80 hours of wall time; E1 to E4 add 20 to 40 hours that only partly overlap. **100 to 160 hours**, 200 if a frozen statement has to change late or the field kernels go badly.

## 9. Risks

1. **The field-arithmetic kernels.** `clmul` (273), `K::inv` (948), `multilinear_eval<K>` (492, unrolled), `Scaled::mul` (290), `eq_kernel` and `multilinear_eval<E>` (about 1,000 each), `fold_row` (970), `RingWeight::evaluate` (1,057), `GluedWeight::evaluate` (1,496), `Form::evaluate` (834), `keccak::open` (1,900, `instance_weights` inlined) and `ring_switch`'s 17 squaring chunks: about 12,000 instructions of straight carry-less and `E` arithmetic at O3. The legacy proofs closed values by `ac_rfl` after the executor because the Model mirrors the Rust's operation order; at O3 the schedule interleaves and shares subterms, `bv_decide` and `native_decide` are forbidden, and a mismatch means hand-written `BitVec` lemmas. Mitigation: F1's `clmul` is the probe; if `ac_rfl` does not close a part in seconds, F writes **block lemmas** once (the inlined `reduce`, the Karatsuba combination of three `clmul`s into `E::mul`, `spread`) as Model-level identities over `BitVec 64` proved by the bit-level `simp` sets the legacy `Spec/Field` modules use, and the other tracks apply them by `rw` at the executor's leftover goals. Budgeted at 20 to 60 agent-hours; the lead re-projects after F1.
2. **A frozen statement is wrong** (P0's `deallocate` lesson: a hypothesis proved nothing until refuted). Mitigation: capture fuzz on every dynamic call before the freeze (vacuity of `Pre` and truth of `Post` on the fixtures), two independent statement reviews in I, and section 2.4's change procedure. A late change costs a re-pointing round in every user (10 to 25% of a wave).
3. **Functions with 100 to 180 calls** (`tables`, `verify_bus_balance`, `verify_stacked_opening`, `walk`): many cuts, each with a frame-slot invariant (the human work P0 named). Mitigation: the maps, with each cut predicate checked by `capture.py` at its program counter on the fixtures before any proof uses it.
4. **Representations drift from the layouts.** Mitigation: `GenF/Layouts.lean` from the compiler, not from reading; every `…AtH` docstring cites the type's offsets there.
5. **Two-sidedness lost on the way up.** `CompleteVerdict` needs every post on `walk`'s path two-sided and every stop exact; one one-directional post blocks E3. Mitigation: `WFcommon.md` section 3 makes it a rule, reviewers check it, and a one-directional post needs the lead's approval and a row in `status.md`'s notes.
6. **The pilot's partial statements** (`ring_switch`'s `RsSpec` over an abstract transcript with a fixed `rsD = 1280`; `verify_stacked_opening`'s local contracts) are weaker than the frozen contracts. Their parts are re-proved in new modules where needed (as P-A did for the pilot's `Bytecode::new` parts); the reuse saves less than their line count suggests.
7. **Host resources.** Heavy modules reach 9 GB; `walk`- and `main`-level files will reach more. Mitigation: `WFcommon.md` section 8's gate (60 GB available), at most two heavy builds per agent, `lean-slot.sh` across agents.
8. **Upstream changes reshape the image.** A change to `crates/verifier` re-lifts many templates. The campaign pins `imageF.sha256`; upstream merges into this branch wait for E4.
9. **Merges.** Six tracks write disjoint area modules; `status.md` rows are pre-filled so that each track edits only its own lines; `Shared/` changes only through the lead.

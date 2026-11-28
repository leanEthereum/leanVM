# Defence: wave 8, track P4 (spec audit)

Base `328df523c` (brief commit on `95018714d`). Head `fd753e9c8`. Branch `formal/rv64mc-partial-p4`, worktree `/home/devops/leanEthereum/leanVM-t2`. Commits:
- `0c08e317b` DigestPost frame refuted; corrected digest contracts (item 1)
- `e1f345231` multilinear_eval::<K>, ring_coefficients, ring_target as compiled (item 2)
- `7955562a2`, `c80d81a19` dot over owned slices (item 2)
- `f3f7554c8` eq_eval, poly_eval, index_mle, padding_weight, ring_psi over owned slices (item 2)
- `fd753e9c8` spec audit: corrected second contracts (item 3)

Every change is a new file, plus `README.md` and `notes/status.md` (`git diff 328df523c --stat`: no existing `.lean` file modified). No `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide`. Every new `Table` theorem and `KeccakHashSlotT.total`, `keccakHash_byteFrame_false` and each `XOwn.ok` pin `[propext, Classical.choice, Quot.sound]` by `#guard_msgs`.

Build (after the last edit, all new modules): `timeout 1900 campaign/scripts/lean-slot.sh --timeout 1800 lake build Rv64mc.Table.MultilinearP8p4 Rv64mc.Spec.Whir.StackedOpeningR Rv64mc.Spec.Whir.RingSwitchR Rv64mc.Spec.Runtime.MemsetOwned Rv64mc.Spec.Transcript.SumcheckS Rv64mc.Proof.Multilinear.DotOwn` -> `Build completed successfully (5324 jobs).`; earlier `lake build Rv64mc.Spec.Merkle.MerkleStack Rv64mc.Table.DigestScratch Rv64mc.Spec.Runtime.InputStack Rv64mc.Spec.Multilinear.MultilinearEvalKV Rv64mc.Spec.Whir.RingSwitchR` -> `Build completed successfully (6962 jobs).` Only warnings: the pre-existing `Proof/Field/Reverse.lean`, `ESumBlockT.lean` module-system notes. No raised `maxHeartbeats`; `DigestScratch` sets `maxRecDepth 100000` as `CopyScratch` does, for the kernel's `decide` on the witness.

## D1. `DigestPost`'s frame is false at the image (item 1)

- **What**: `Table/DigestScratch.keccakHash_byteFrame_false : ¬ Spec.Hash.KeccakHash.spec env (liftProg fns) Idx.Verifier.Hash.KeccakHash Needs.Verifier.Hash.KeccakHash` (the image's `env`, its `need`). New `Proof/Hash/KeccakHashSlotT.lean`: `HashSlotT` = `HoldsT (HashPreT env) SlotPost DigestOut` with `SlotPost regs _ _ m' := m'.getMem (regs .x2 - 8) = regs .x1`, proved (`total`) by `KeccakHashT`'s parts with `Cont`/`Ctx` restated and `ret_of` reading the saved slot from `MemInv` (`saves_get`); `DigestScratch.keccakHashSlot` its instance at the image.
- **Why not a concrete run**: `Core/LocalRun` runs no calls and `keccak_hash` calls `keccak_f` (thousands of steps through closure-chained memory in the kernel). Instead: `HoldsT.of_holds (keccakHashSlot) (spec [])` gives a total contract with both posts; at the entry (`CopyScratch.entryM onesAtSlot`: static data, slot `stackTop - 8` all ones, no code; `regs0`: ra `0x1000`, sp `stackTop`, digest `0x10000000`, no data) the posts disagree on the slot's low byte (`DigestPost`'s `ByteFrame`: `0xff`; `SlotPost`: low byte of `0x1000` = 0), so the continuation is `False`, and `total_false` (a `Total` with postcondition `False` holds nowhere: induction, `next` has a successor) closes it. Stop is the default empty (`KeccakHashSafeT` has no stop).
- **Claims**: the witness meets `Holds.pre`, `HashPreT`, `KeccakHash.Pre` and `Windows` (the four `refine` bullets of the proof; `windows0` from `env_windows`, `entryM_next`, code `none`); the only hypothesis of `keccakHashSlot` is the keccak tables, discharged by `EnvFacts.hk`, so the refutation is unconditional.
- **Corrected contracts** (`Spec/Hash/DigestStack.lean`, `Spec/Merkle/MerkleStack.lean`, `Spec/Runtime/InputStack.lean`): `DigestPostS env top m a m' d := BytesAt m' a d ∧ ∀ b, ¬InRange a 32 b → OffStack env top b 1 → m'.getByte b = m.getByte b` (as `CopyPost`); `KeccakHash.specS`, `HashPair/HashLeaf/Root.specS`, `InputDigestSpecS`, each with the first's `Pre` and `Out`, each implied by the first (`specS_of_spec`, `inputDigestSpecS_of_spec`). Merkle and `Input::digest` have frames (save ra; `Input::digest` template steps 0 to 6) so their `DigestPost`/last conjunct is false for the same reason; argued, not refuted by a run (`Input::digest`'s total contract has `AbortStop`, which `total_false` cannot use).
- **Which callers move**: none have proofs: 5, 119 to 122 are all class C. A future proof of them or their callers uses `specS`.
- **Pre at call sites (unchanged Pre)**: keccak_hash: `Bytecode::new` step 73 (slot `sp+0` own frame: `DigestSlot`'s `Owned` by `top ≤ a`; data `x20` heap: `Owned` by `≤ NEXT`), `hash_leaf` tail call (slot its own `a0`, data its `Live` leaf), `hash_pair` step 106 (slot `x8` = its `a0`; data `sp+0`, 64 bytes of its frame). Merkle/Input: audit group B rows 119 to 121 (Root at `Transcript::merkle` 86, hash_leaf at Root 13, hash_pair at Root 28), Input at `main` 50 and 222 (result `sp+0x98`/`sp+0xe8`, reader `sp+0x48`).
- **Post use**: callers read the digest (`BytesAt`) and their own frame/heap afterwards; those bytes are at or above the callee's `top` or below `NEXT`, i.e. `OffStack`, so `DigestPostS` keeps them.

## D2. `multilinear_eval::<K>`, `ring_coefficients`, `ring_target` as compiled (item 2)

- `Spec/Multilinear/MultilinearEvalKV.lean`: `Pre := Owned slot (a0, 24)`; `Post := ResultEAt m' a0 (multilinearEvalRust [eNew a1, eNew a2] [ofLimbsW (a3, a4)])`; `Out := SretOut 24`. Evidence: template 59 steps 13 to 17 save `a1..a4` as values, 35 to 38 store `a1`, `a2` as two `E`s; no `Err` path (steps 81 to 83 write tag 0 and the value). Sites (`sites3.py multilinearEvalK`): `walk` 436 and 484, `a0 = sp+0x2c0` (walk's frame: `Owned` by `top ≤ a`), `a1 = x26`, `a2 = x19`/`x21`, `a3, a4 = x24, x25` (the challenge's limbs). Post user: `walk`'s `ColumnClaim` value.
- `Spec/Whir/RingSwitchR.lean`: `CoefficientsPreR` (slot `a0`; `f` in `a1` by `FAt`: 8 elements, `EListAt`, `Live`; `g` as `ESlice a2 a3`), `TargetPreR` (`s` `ESlice a0 a1`, `f` `FAt a2`, `g` `ESlice a3 a4`), with the first Posts. Sites: `ring_switch` steps 35 to 40 (slot `sp+0x38`, `f = x20` samples' buffer, `g = x20+0x80`, len `x22-8`) and 41 to 47 (`s = (x19, x18)`, verify_keccak's `slices` buffer). `f`, `g` in `samples`' heap buffer (`Live`; an empty `g` points at the buffer's end, `≤ NEXT`). Agrees with `RingCoefficientsT.PreT`/`RingTargetT.PreT`.

## D3. Stack-slice partial contracts (item 2)

- **What**: `Proof/Multilinear/DotOwn.lean` (`PreOwn`: `SliceArgs` ×2 ∧ `OwnSlice` ×2; `specOwn`; `ok`), `EqEvalOwn`, `PolyEvalOwn`, `IndexMleOwn`, `PaddingWeightOwn`, `Proof/Whir/RingPsiOwn` (`specOwn` over each `XOwnT.PreT`, same `Post`), each proved as the first `X.ok` with `OwnSlice.load` (or the OwnT `body_val`) in place of `EListAt.load`, and the end bound from `OwnSlice.end_lt`/`SliceArgs` in place of `live_bound`. `Table/MultilinearP8p4`: `dotOwn`, `eqEvalOwn`, `polyEvalOwn`, `indexMleOwn`, `paddingWeightOwn`, `ringPsiOwn`; hypothesis `hd` (clmul table) only (callees `Field.eMul`, `Field.eSquare`, `Runtime.assertFailedUsizeUsize`).
- **Why `OwnSlice` and not `DotOwnT.PreT` for dot** (`c80d81a19`): `DotOwnT.PreT` asks `Owned` even of an empty slice; `verify_keccak` step 578 passes `next_scalars`' possibly empty vector whose pointer `FreshVecE` does not state (the total side needed a third contract, `VerifyKeccakT/DotNe`). `PreOwn` admits it; `DotOwnT.PreT → PreOwn` (`preOwn_of_preT`), so every site the total proofs discharge meets it.
- **Why not from the total contracts**: the hybrid bridge for `AbortStop` (`dot`, `eq_eval` abort on unequal lengths) is track P0's, not on this branch; the partial ports are windows-free and need nothing from P0.
- **Pre at sites**: each `XOwnT.PreT`/`OwnSlice` is what the total proofs discharge at every site (`notes/total-status.md` line 35 lists the sites: 158 steps 47/80/99 frame slices `of_frame`; 60 step 578; `eq_above`, `StackWeight::evaluate`, `GluedWeight::evaluate` for `eq_eval`; 85, 152 ×2, 138, 134 for `poly_eval`; 48 ×2 for `index_mle`; 48 for `padding_weight`; 134 for `ring_psi`). `Dot.Pre`/`X.Pre` do not imply the new ones (`Live` gives no alignment), so the first contracts stay for their current users.
- **Post use**: unchanged `Post` (the value in `a0`, `a1`), what every caller reads.

## D4. Audit of the 66 class-C specs (item 3)

Method: for each, its `Pre`/`Post`/`Out` against the template's entry and returns (`tmpl.py`), and every call site (`sites3.py <linkField> N`: the N instructions before each call), cross-checked with the total `PreT` and `notes/total-status.md`'s call-site facts. Done by three read-only sub-reviews and checked by me where a fix resulted (the root `memcpy` in `verify_whir`: template steps 608 to 613 reproduced; `ring_switch` sites; `sumcheck`'s static sites agree with `TranscriptT7b.eqFactorsStatic`). Scripts: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p4/sites3.py`, `tmpl.py`.

| idx | function | verdict | note / correction |
| --- | --- | --- | --- |
| 3 | try_allocate_in @rv64 | ok | `main` 60/103/144/182/211, sret frame |
| 37 | try_allocate_in | ok | 4 sites, sret frame |
| 38,115,117,124,169,173,178 | `reserve`s | ok | header always a frame slot or passed `&mut Vec`; instances (align,size): E (8,16), Option<E> (8,24), K (8,8), u8 (1,1), Form (8,24), usize (8,8), BusBlock (8,48) |
| 55 | Vec<E>::clone | ok | walk 353/429/477 |
| 58 | E from_elem | ok | |
| 69,71,72 | drops | ok | Pre True; stores below own sp only |
| 212 | GenericShunt (scalars) | ok | next_scalars 19, 55 |
| 5 | Input::digest | fix (D1) | `InputDigestSpecS` |
| 7 | main | ok (trusted, report only) | |
| 223, 225 | memcpy, memmove | fixed earlier | |
| 224 | memset | **fix** | `SetPre` allows dst at `NEXT` (in a window) or static data, breaking `Holds.post`'s `Env.Frame`/`env.Static`: `MemsetSpecO` (dst `Owned` unless empty; implied by `MemsetSpec`); 12 sites: fresh block or frame slot (Sponge::new 31: its sret + 0xe0, a caller's frame) |
| 114 | keccak_f | ok | 5 sites, state in frame |
| 123 | xor_block | ok | keccak_hash 32, 60 |
| 213 | Sponge::new | ok | |
| 44 | next_scalars | ok | 14 sites |
| 78 | Transcript::merkle | ok | queries heap; root is verify_whir's a5 |
| 85 | sumcheck | **fix** | `Live` eqs fails at 3 static sites (verify_bus_balance 284-285, verify_keccak 446-447, verify_layer 220-221: `.rodata` 0xa000...): `Sumcheck.specS` (`Live ∨ InStatic`, `[heapEnd, nextAddr)`, which `Env.MayWrite` excludes) |
| 107 | sumcheck_round_poly | **fix** | `Safe` fails for sumcheck 59's static pointer; read before any call (steps 18, 21, 22): `SumcheckRoundPoly.specS` with `OffStack` |
| 30 | E::sum (bits) | ok | instance_weights 106 |
| 53 | powers | ok | doc omits dead `grow_one` (step 64) |
| 96 | Scaled::new | ok | |
| 140 | instance_weights | ok | |
| 45 | build_layout | ok | walk 79 |
| 119-121 | Merkle | fix (D1) | frames; Pre ok at Root 13/28, merkle 86 |
| 122 | keccak_hash | fix (D1) | refuted |
| 59 | multilinear_eval::<K> | fix (D2) | |
| 90 | multilinear_eval::<E> | ok | doc names `try_allocate_in`, step 29 calls `alloc` |
| 101 | eq_above | ok | |
| 131 | stack_point | ok | |
| 137 | eq_kernel | ok | 11 sites, points heap |
| 174 | stack_offsets | ok | |
| 48 | verify_bus_balance | ok | walk 133 |
| 54 | table_sumcheck | ok | walk 284, 15 argument words incl. stack args |
| 161 | Bytecode::evaluate | ok | |
| 215 | Bytecode::new | ok | main 27 |
| 219 | counting_sort::<usize> | ok | block_members 52 |
| 42 | walk | ok | via verify_execution's tail call, `checked` folded |
| 47 | read_ood | ok | |
| 66 | verify_stacked_opening | **fix** | passes its a1 as verify_whir's a5, so writes the root: `specR` (`OutR` with the root; `PreR` root apart from transcript and proof) = `VerifyStackedOpeningT` PreT/Out |
| 88 | closure#1 (basis) | ok | |
| 61 | ring_switch | **fix** | calls `grind_check` (step 17) needing `ProofSafe`, which `SwitchPre` lacks; slot vs proof, header vs transcript apart: `switchSpecR` = `RingSwitchT.PreT`'s conjuncts; walk 589 meets them |
| 103 | ring_weight | ok | |
| 74 | verify_whir | **fix** | `memcpy(*(sp+0xb8) = a5, sp+0x1c8, 32)` (steps 94, 608-613) writes the root: `whirSpecR` (`OutWhirR`; root apart from transcript and proof; `CapApart` of captures and scales header from both) = `VerifyWhirT` PreT/Out |
| 75 | derive_config | ok | queries static via `DataWords` |
| 76 | Subspace::new | ok | at 74 `mu < 64` from `deriveConfigRust` |
| 77 | sample_queries | ok | |
| 79, 80, 82, 83, 97, 116, 126 | Subspace::at, novel_eval, ext_row, fold_row, induced_weight, novel_basis, subspace_roots | ok | |
| 133, 134 | ring_coefficients, ring_target | fix (D2) | |

The corrected second contracts are statements only (class C). `MemsetSpecO` is implied by `MemsetSpec` (stronger pre); `specS` of sumcheck and round poly, `specR`, `whirSpecR`, `switchSpecR` have different (weaker or extra) obligations and are not claimed to follow from the first contracts. The partial A proofs that take `MemsetSpec` as a hypothesis (`Duplex`, `LinearTranspose`, `Table/Keccak`, `Table/Transcript`, `Table/Runtime`) still name the false `MemsetSpec`: they should move to `MemsetSpecO` (their sites are frame slots or fresh blocks, so the extra conjunct is dischargeable): not done.

## Not done

- Item 4 (D specs for the level 1 to 3 functions of P3/P5): not started, budget.
- `Input::digest` and the Merkle frames are argued, not refuted by a machine-checked run.
- Moving the five `MemsetSpec` users to `MemsetSpecO` (D4).
- `MultilinearEvalKV`, `RingSwitchR`, `StackedOpeningR`, `SumcheckS`, `MemsetOwned` are unproved statements; their call-site discharge is argued from `sites3.py` and the total `PreT`s, not checked in Lean.

## Where to look hardest

- `DigestScratch`: that the entry really meets `Holds.pre ∧ Windows ∧ HashPreT ∧ KeccakHash.Pre` (it is checked by Lean, but the `decide`s on `env`'s concrete addresses are where an unintended vacuity would hide), and that `KeccakHashSlotT` changes only `Cont`, `Ctx`, `ret_of`, `total` relative to `KeccakHashT` (`diff` the parts: only `MemInv.` prefixes and `ret_of`'s extra argument).
- `SumcheckS.InStatic`: whether words in `[heapEnd, nextAddr)` that are not `env.data` words are really never written (argued from `Env.MayWrite`; a proof would need the frame to exclude them).
- `StackedOpeningR.CapApart` restates `VerifyWhirT.CapAway`'s first two conjuncts only; the claims' conjunct is dropped because `ClaimsAt` puts the claims in the heap.

## Amendments, round 2 (answering `review-w8p4-R1.md`)

Head `f0d7f058b`. New commits: `82a24ad86` (R1-1, R1-2, R1-3, R1-4, R1-5), `f0d7f058b` (re-sweep). Build after the last edit: `timeout 1900 campaign/scripts/lean-slot.sh --timeout 1800 lake build Rv64mc.Spec.Runtime.CloneR Rv64mc.Spec.Transcript.MerkleR Rv64mc.Spec.Whir.FoldRowR Rv64mc.Spec.Hash.XorBlockR Rv64mc.Spec.Bytecode.CountingSortUsizeR Rv64mc.Spec.Layout.BuildLayoutR Rv64mc.Spec.Runtime.InputStack Rv64mc.Spec.Bus.BusR Rv64mc.Spec.Multilinear.EqKernelR Rv64mc.Table.MemsetScratch Rv64mc.Table.MultilinearP8p4 Rv64mc.Table.DigestScratch` -> `Build completed successfully (7002 jobs).` (only the pre-existing `Reverse`/`ESumBlockT` notes). No existing `.lean` file changed; all new lines at most 120 characters.

- **R1-1, fixed** (`Spec/Bus/BusR.lean`). `VerifyBusBalance.PreR` = `Pre ∧ ProofSafe (a2) ∧ Apart slot proof ∧ Apart slot layout ∧ Apart layout transcript ∧` the bytecode (`m.getMem (a1 + Layout.bytecode)`, 32 bytes) apart from slot and transcript: `BusBalT.Ctx`'s `apSP`, `apSL`, `apLT`, `tO` and `BcApart`. `TableSumcheck.PreR` = `Pre ∧ ProofSafe (transcript) ∧ Apart slot proof ∧ sp + 32 ≤ transcript ∧ sp + 32 ≤ slot`: `TableSumcheckT.Ctx`'s `tO`, `apSP`, `hT`, `hS`. Sites: walk 133 and 284: slot `sp+0x2c0`, layout `sp+0x200` (to `0x2c0`), transcript `sp+0x98` (to `0x200`), stack words `sp+0..0x18`, proof and bytecode in `main`'s frame; every conjunct by offsets.
- **R1-2, fixed** (`Spec/Multilinear/EqKernelR.lean`): `PreR = Pre ∧ InFrame sp slot 24`; with the point `Live`, apart. 11 sites (`verify_bus_balance` 324, `Bytecode::evaluate` 27, 32, `open` 78, 85, `verify_keccak` 113, 167, 237, `verify_layer` 55, 251, 256), each a slot `sp+k` of the caller (sub-audit B round 1 and the reviewer's reading).
- **R1-3, fixed**: the false clause removed from `MemsetOwned`'s docstring.
- **R1-4, fixed**: `Table/MemsetScratch.memset_next_false : ¬ MemsetSpec env (liftProg Gen.fns) Gen.Idx.CompilerBuiltins.Mem.Memset need` (any `need` with room), a concrete run (`Isa.lrunReturns`, `decide`) of `memset(nextAddr, 0, 8)` from `CopyScratch.entryM`, returning with `env.next m' < heapStart = env.next m`, against `Env.Frame`'s first conjunct; axioms pinned. `notes/status.md` gains a bullet listing the `Table` theorems that take `MemsetSpec` and so hold vacuously (229, 36, `Table/Transcript`'s sponge chain), and rows 229 and 36 are annotated.
- **R1-5, fixed**: `Spec.Runtime.DigestPostS` renamed `InputDigestPostS`.

### Re-sweep (patterns (a) and (b), every class-C row)

Two read-only sub-audits, given the code and the two patterns (not my verdicts), each fix then checked by me against the template (`tmpl.py`): fold_row steps 32-35, 63-64, 74-75; xor_block steps 1-3; clone steps 34-40; merkle steps 36, 86-91. New `fix`es, each with a second contract:

| idx | function | defect | second contract | sites |
| --- | --- | --- | --- | --- |
| 55 | Vec<E>::clone | header written (34-36) before `memcpy` reads the source (40); both only `Owned` | `CloneESpecR` (`Spec/Runtime/CloneR`): `Apart slot source` | 11 sites, slots `sp+k`, sources heap or empty |
| 78 | Transcript::merkle | opening offset written (36), root read by `memcmp` (91); root only `Safe` | `Merkle.specR` (`Spec/Transcript/MerkleR`): root apart from transcript | verify_whir 351, 710: root is `WhirPreR`'s, already apart from the transcript |
| 83 | fold_row | rounds re-read (32-35) after in-place buffer writes (63-64); header reloaded (74-75), only `Owned` | `FoldRow.specR` (`Spec/Whir/FoldRowR`): header `InFrame`, buffer apart from rounds | verify_whir 501 (`sp+0x228`), 736 (`sp+0x1e8`); buffer allocated after the rounds' last growth (235) |
| 123 | xor_block | `s0` saved at `sp-8` (1) before the block is read (2..); block unplaced | `XorBlock.specR` (`Spec/Hash/XorBlockR`): block `Owned` | keccak_hash 32 (caller-owned data), 60 (`sp+0xc8`) |
| 219 | counting_sort::<usize> | header written (63-65, 70) before items (69, 71) and lens (75) are read; slot only `Owned` | `CountingSortUsize.specR`: slot `InFrame` | block_members 52, `sp+0x18`, heap buffers |
| 45 | build_layout | slot writes (485-499) not kept apart from the bytecode's heap blocks that `Post` states | `BuildLayout.specR`: slot `InFrame` | walk 79, `sp+0x2c0` |
| 5 | Input::digest | reader only `≥ stackLimit`, may lie in the 48 prologue bytes read later through `Input::word` (11-23) | `InputDigestSpecS` strengthened (my own file): `sp ≤ a1`, as `InputDigestT.DigestPreT`; still implied by `InputDigestSpec` | main 50, 222: reader `sp+0x48` |

Rows confirmed `ok` for both patterns with ordering evidence (sub-audits' step numbers): 3, 37, 38 (and the other reserves by the same body), 58, 212 (`Objects` has ProofSafe and every apartness), 213, 44, 85, 107 (eq read at 18-22 before any write), 30, 53, 96, 140, 90, 101, 131, 174, 161, 215, 42, 47, 77, 88, 103, 75, 76, 79, 80, 82, 97, 116, 126, 114; the second contracts 66, 74 (`StackedOpeningR`), 61 (`switchSpecR`), 133, 134, 59, 122, 119-121 re-checked clean. Pattern (a) now holds for every transcript-holding spec: 44, 47, 77, 78, 85, 107, 212 (by `SlotArgs`/`Objects`), 61, 66, 74, 48, 54 (by their second contracts).

Corrected D4 table verdicts: 48, 54, 137, 55, 78, 83, 123, 219, 45 move from `ok` to `fix`; 5 keeps `fix` with the stronger precondition.

### Not done (round 2)
- Moving the `MemsetSpec` users to `MemsetSpecO`, and the partial users of the other first contracts: none of the round-2 functions has a partial proof that uses its first contract except through `Table` hypotheses (`keccak_f`'s, not changed).
- Item 4 still not started.

## Coordinator note (merge)

Round-2 review nits: R2-1 and R2-4 fixed in the merge (CloneR and MerkleR docstrings). R2-2: `BusR` keeps the bytecode apart over `Layouts.Bytecode.byteSize` (64 bytes), stronger than the 32 stated above. R2-3: `MemsetScratch` raises `maxRecDepth` as `CopyScratch` does.

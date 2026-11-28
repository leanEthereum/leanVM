# Status of the machine-code proof campaign

At `8ac1a6c36`. Classes: **A** proved and instantiated at the image (`liftProg Gen.fns`, `Gen.Idx.<Module>`, `Gen.Needs.<Module>`) in `Rv64mc/Table/*.lean` (or `Final/` for `_start`); **B** an `ok` over the template in `Proof/**` with no instance at the image; **C** a contract in `Spec/**` (or `Final/MainSpec.lean`) and no proof; **D** nothing. Function indices are `Rv64mc/Gen/index.tsv`'s.

## Summary

| class | functions | instructions |
| --- | --- | --- |
| A | 94 | 3161 (15.1%) |
| of which no open hypothesis at the image | 47 | 1414 |
| B | 0 | 0 |
| C | 66 | 9758 (46.7%) |
| of which partly proved | 2 (`main`, `counting_sort::<usize>`) | 417 |
| D | 70 | 7969 (38.2%) |
| total | 230 | 20888 |

* "No open hypothesis": every hypothesis of the Table theorem is discharged by another Table theorem (the panic chain, `grinding_bits`, `E::square`, `Scaled::mul`, ...) or is one of the environment facts `hnext`/`hend` (written `env` below), which are `rfl` at `Rv64mc.env` (checked). The other 47 A functions rest on open leaves: the class-C contracts of `compiler_builtins`' `memcpy`/`memset`/`memmove` (223 to 225), `Vec<E>::reserve` (38), `Sponge::new`, `Scaled::new`, `induced_weight`, `ring_weight`, `eq_above`, `stack_point`, the drops of `Vec<Table>` and `Vec<BusBlock>`, `walk` and `main`; and image data facts not discharged (the `clmul_low` constant `d_c8_d07a1b83` as `DataRef.Words`, written `clmul table`; the `n_constraints`, `count_columns`, WHIR query and `linear_transpose` pi/rho/magic tables).
* `memcpy`'s and `memmove`'s contracts (`MemcpySpec`, `MemmoveSpec`, 223 and 225) were false of their templates, which keep scratch below the entry's stack pointer (`Table/CopyScratch.lean`, by concrete runs); they now keep only the bytes apart from that stack and ask `CopyApart` of their ranges (`Spec/Runtime/Mem.lean`). For the same reason `Digest::words`' partial `spec` (`Spec/Hash/DigestWords.lean`) asks its digest apart from that stack, so `Table/Hash`'s instance of it states a contract with that precondition. `MemcpySpec` and `MemmoveSpec` stay class C, with a precondition met with bytes to copy (`copySpec_pre_inhabited`) and no run found refuting them (the pinned runs: `copies`, `memcpy_copies_aboveTop`, `memmove_copies_overlap`). `memcpy`'s partial contract under its total precondition and `Windows` follows from the total one (`Table/MemT.memcpyHolds`), but `MemcpySpec`, whose precondition has neither, does not, and no partial caller up to `main` has `Windows`; so the rows below still name `memcpy (223)`. Removing it takes a partial proof of `MemcpySpec`: `MemcpyT`'s, replayed without `Windows` and `WinOk`.
* `memset`'s first contract `MemsetSpec` (224) is false of its template: `memset(NEXT's address, 0, 8)` zeroes `NEXT` (track P4, `Table/MemsetScratch.memset_next_false`). Every theorem that takes `MemsetSpec` as a hypothesis is vacuous at the image until re-proved over the corrected `MemsetSpecO` (`Spec/Runtime/MemsetOwned`): the `Table/Transcript` `Duplex` section (`duplex`, `absorb`, `sample`, `absorbNonce`, `grindCheck`, `nextScalar`, `samples`) and `Table/Keccak.linearTranspose`, and their users. Their rows list it as remaining for those theorems, so summary counts must not count them as closed. The `Duplex` section and `linear_transpose` are re-proved over `MemsetSpecO` in `Table/TranscriptP8P1` and `Table/KeccakP8P1` (`Proof/Transcript/DuplexO`, `Proof/Keccak/LinearTransposeO`).
* `ring_weight`'s first contract `RingWeight.spec` (103) is false of its template, argued, not refuted by a run (track P3b, `defences/runW8p3b.md`): its `Pre` admits an unaligned non-empty `r`, whose values `EListAt` reads at unaligned keys while `memcpy` copies the aligned doublewords around them, so the result need not match `r`. Every theorem taking it as a hypothesis is vacuous at the image: `Table/Whir.stackWeightEvaluate` (99) and the windows-free `Table/Whir.ringWeightEvaluate` (100). The corrected contract adds the alignment (`Table/WhirP8P3b.ringWeightW`). Both functions now have windowed contracts over it instead (`Table/WhirP8P3b.ringWeightEvaluateW`, `Table/WhirP8P3c.stackWeightEvaluateW`).
* `DigestPost`'s frame (`Spec/Hash/Keccak.lean`) keeps every byte outside the digest, the callee's own stack included: false for `keccak_hash` at the image (`Table/DigestScratch.keccakHash_byteFrame_false`: it saves `ra` at `sp - 8` and leaves it there; refuted from the partial contract and a total one stating that slot, `Proof/Hash/KeccakHashSlotT`, since `Core/LocalRun.lean` runs no calls). Corrected second contracts keep only the bytes apart from that stack (`OffStack`): `KeccakHash.specS` (`Spec/Hash/DigestStack.lean`), `HashPair.specS`, `HashLeaf.specS`, `Root.specS` (`Spec/Merkle/MerkleStack.lean`: each has a frame and calls `keccak_hash`), `InputDigestSpecS` (`Spec/Runtime/InputStack.lean`: `Input::digest` saves six registers below its entry's stack pointer; argued from the template, not refuted by a run). Each first contract implies its second (`specS_of_spec`). No partial proof used the first contracts' frames (all five functions are class C), so no caller moves; a proof of any of them, or of a caller, uses the second contract.
* Every template proof (`Proof/**` `ok`) has its Table instance, so B is empty. Partial proofs: `main` (stream loop, entry preconditions, `Base`: `Proof/Walk/Main{Base,Entry,Stream}.lean`), `counting_sort::<usize>` (its counting and prefix-sum loops).
* **End theorem.** `Rv64mc.rv64_sound (hmain : MainSpec env (liftProg Gen.fns) Gen.Start.link.main.idx need) : AllDecode image ∧ Sound image` (`Final/End.lean`) and `Rv64mc.Table.Walk.rv64_sound_of_main (hmain : MainSpec Rv64mc.env (liftProg Gen.fns) Gen.Idx.Main Gen.Needs.Main) : AllDecode image ∧ Sound image`. `MainSpec env p i need := ∀ words, Holds env p i need (MainPre env words) (MainPost words)`, `MainPost`: `a0 = 0 → Verdict words`; `Sound img`: every loaded input whose run halts with `0` decodes to `(bytecode, publicInput, proof)` with `verify bytecode publicInput proof = true`. Its one hypothesis is `main`'s contract, which is class C: nothing below `main` (including `verify_execution`'s Table instance) is composed into the end theorem yet. `#print axioms` (by `lake env lean`) of `rv64_sound`, `rv64_sound_of_main`, `loaded_nonempty` and all 97 Table theorems: `[propext, Classical.choice, Quot.sound]`; the committed `#guard_msgs` guards agree. `kernel_eq` adds `Eq.refl` theorems (no `ofReduceBool`).
* **Build.** `lake build Rv64mc` green at HEAD (6135 jobs, warm); `git status` clean, no untracked WIP.
* **Hand-written lines** (non-blank, `Rv64mc/`): Proof 10630, Spec 3369, Table 839, Model 12011, Core 832, Tactic 3182, Final 414, Link 54; total 31331 (the top-level `Rv64mc/*.lean`, 419 more, and the generated `Gen/` not counted). `sorry`, `admit`, `native_decide`, `bv_decide`, `axiom`: 0 in code across these and `Gen/`; one in a comment (`Model/TestsPcs.lean:198`, "the axiom footprint").

## By family

Family totals are `class count/instructions`.

### Alloc, Core (runtime) (A 30/373, C 15/396, D 21/1660)

| # | function | instr | class | where | remaining hypotheses |
| --- | --- | --- | --- | --- | --- |
| 3 | `<alloc::raw_vec::RawVecInner>::try_allocate_in @verifier_rv64` | 47 | A | Table/AllocP8P1 `tryAllocateInRv64` | env |
| 8 | `alloc::raw_vec::handle_error` | 5 | A | Table/Runtime `handleError` | none |
| 9 | `alloc::raw_vec::capacity_overflow` | 2 | A | Table/Runtime `capacityOverflow` | none |
| 10 | `<alloc::vec::Vec<_, _>>::remove::assert_failed` | 2 | A | Table/Runtime `removeAssertFailed` | none |
| 11 | `<alloc::vec::Vec<_, _>>::split_off::assert_failed` | 2 | A | Table/Runtime `splitOffAssertFailed` | none |
| 12 | `core::panicking::assert_failed_inner` | 2 | A | Table/Runtime `assertFailedInner` | none |
| 13 | `core::panicking::panic_fmt` | 2 | A | Table/Runtime `panicFmt` | none |
| 14 | `core::panicking::assert_failed::<usize, usize> @core` | 3 | A | Table/Runtime `assertFailedUsizeUsize` | none |
| 15 | `core::slice::index::slice_index_fail` | 2 | A | Table/Runtime `sliceIndexFail` | none |
| 16 | `core::panicking::panic_bounds_check` | 2 | A | Table/Runtime `panicBoundsCheck` | none |
| 17 | `core::panicking::panic_nounwind_fmt` | 2 | A | Table/Runtime `panicNounwindFmt` | none |
| 37 | `<alloc::raw_vec::RawVecInner>::try_allocate_in @verifier` | 56 | A | Table/AllocP8P1 `tryAllocateIn` (over MemsetSpecO) | env |
| 38 | `<alloc::vec::Vec<verifier::field::E>>::reserve @verifier` | 10 | A | Table/AllocP8P1 `reserveE`; Table/AllocP8P2h `reserveEA` (the corrected `ReserveSpecA`, Spec/Runtime/VecReserveAligned: the grown block 8-aligned, which `next_scalars` 44 needs for the elements' words; `Proof/Runtime/ReserveA/`) | env |
| 39 | `<alloc::raw_vec::RawVecInner<_>>::reserve::do_reserve_and_handle::<...` | 11 | A | Table/Runtime `doReserve`; with memcpy: Table/RuntimeP8P1 `doReserve`; with the new block 8-aligned: Table/AllocP8P2h `doReserveA` | env |
| 40 | `<alloc::raw_vec::RawVecInner>::grow_amortized @verifier` | 41 | A | Table/Runtime `growAmortized`; with memcpy: Table/RuntimeP8P1 `growAmortized`; with the new block 8-aligned: Table/AllocP8P2h `growAmortizedA` | env |
| 41 | `<alloc::raw_vec::RawVecInner>::finish_grow @verifier` | 66 | A | Table/Runtime `finishGrow`; with memcpy: Table/RuntimeP8P1 `finishGrow`; with the new block 8-aligned: Table/AllocP8P2h `finishGrowA` | env |
| 55 | `<alloc::vec::Vec<verifier::field::E> as core::clone::Clone>::clone ...` | 49 | C | CloneESpec; use CloneESpecR (Spec/Runtime/CloneR): slot apart from the source | - |
| 58 | `<verifier::field::E as alloc::vec::spec_from_elem::SpecFromElem>::f...` | 72 | C | FromElemESpec | - |
| 62 | `<alloc::raw_vec::RawVec<verifier::bus::ColumnClaim>>::grow_one @ver...` | 15 | A | Table/Runtime `growOne_columnClaim`; with memcpy: Table/RuntimeP8P1 `growOne_columnClaim` | env |
| 63 | `alloc::boxed::box_new_uninit` | 11 | A | Table/Runtime `boxNewUninit` | env |
| 64 | `<alloc::vec::Vec<(verifier::StackWeight, verifier::field::E)>>::ext...` | 55 | D | - | - |
| 65 | `<alloc::raw_vec::RawVec<(verifier::StackWeight, verifier::field::E)...` | 15 | A | Table/Runtime `growOne_stackClaim`; with memcpy: Table/RuntimeP8P1 `growOne_stackClaim` | env |
| 68 | `core::ptr::drop_glue::<alloc::vec::Vec<(verifier::StackWeight, veri...` | 1 | A | Table/Runtime `dropVecStackClaim` | none |
| 69 | `core::ptr::drop_glue::<alloc::vec::Vec<alloc::vec::Vec<verifier::la...` | 21 | A | Table/DropP8P1 `dropVecVecForm` | none |
| 70 | `core::ptr::drop_glue::<verifier::layout::Layout> @verifier` | 23 | A | Table/Runtime `dropLayout`; Table/DropP8P1 `dropLayout` | none |
| 71 | `core::ptr::drop_glue::<alloc::vec::Vec<verifier::layout::Table>> @v...` | 25 | A | Table/DropP8P1 `dropVecTable` | none |
| 72 | `core::ptr::drop_glue::<alloc::vec::Vec<verifier::layout::BusBlock>>...` | 21 | A | Table/DropP8P1 `dropVecBusBlock` | none |
| 73 | `core::ptr::drop_glue::<alloc::vec::Vec<verifier::layout::Form>> @ve...` | 1 | A | Table/Runtime `dropVecForm` | none |
| 81 | `<alloc::raw_vec::RawVec<verifier::whir::GluedClaim>>::grow_one @ver...` | 15 | A | Table/Runtime `growOne_gluedClaim`; with memcpy: Table/RuntimeP8P1 `growOne_gluedClaim` | env |
| 84 | `<core::option::Option<verifier::field::E> as alloc::vec::spec_from_...` | 89 | D | - | - |
| 87 | `<[&[verifier::field::E]] as alloc::slice::Concat<verifier::field::E...` | 70 | A | Table/RuntimeP8P3i `concatSliceW` (windowed, new spec Spec/Runtime/ConcatSlice `Pre` (each slice's elements, aligned and a caller's object unless empty) with `ConcatSliceET.PreT`, from the functional total `concatSliceF`, `Proof/Runtime/ConcatSliceEW`, over `specExtendF`; post `ConcatSlice.Post` (a fresh `Vec` of `List.flatten`) with `ConcatSliceET.PostT`) | env |
| 91 | `<alloc::raw_vec::RawVec<verifier::field::E>>::grow_one @verifier` | 15 | A | Table/Runtime `growOne_e`; with memcpy: Table/RuntimeP8P1 `growOne_e` | env |
| 92 | `<alloc::raw_vec::RawVec<verifier::whir::FoldRound>>::grow_one @veri...` | 15 | A | Table/Runtime `growOne_foldRound`; with memcpy: Table/RuntimeP8P1 `growOne_foldRound` | env |
| 106 | `<alloc::vec::Vec<verifier::field::E> as alloc::vec::spec_extend::Sp...` | 34 | A | Table/RuntimeP8P3i `specExtendF` (functional total only, `Proof/Runtime/SpecExtendW`: `SpecExtendT.PreT` and `Vals` (the vector's elements, the source's, aligned, a caller's object apart from the header unless empty) to `SpecExtendT.PostT` and the buffer holding both, over `reserveE`, `memcpy`; no windowed partial contract stated) | env |
| 110 | `<[alloc::vec::Vec<verifier::field::E>] as alloc::slice::Concat<veri...` | 66 | D | - | - |
| 115 | `<alloc::vec::Vec<core::option::Option<verifier::field::E>>>::reserv...` | 10 | A | Table/AllocP8P1 `reserveOptionE` | env |
| 117 | `<alloc::vec::Vec<verifier::field::K>>::reserve @verifier` | 10 | A | Table/AllocP8P1 `reserveK` | env |
| 118 | `<alloc::raw_vec::RawVec<verifier::field::K>>::grow_one @verifier` | 15 | A | Table/Runtime `growOne_k`; with memcpy: Table/RuntimeP8P1 `growOne_k` | env |
| 124 | `<alloc::vec::Vec<u8>>::reserve @verifier` | 10 | A | Table/AllocP8P1 `reserveU8`; keeping the memory when it does not grow: Table/MerkleP8P2d `reserveU8K` (`ReserveSpecK`, Spec/Runtime/VecReserveKeep; `Proof/Runtime/ReserveK`) | env |
| 125 | `<alloc::raw_vec::RawVec<u64>>::grow_one @verifier` | 15 | A | Table/Runtime `growOne_u64`; with memcpy: Table/RuntimeP8P1 `growOne_u64` | env |
| 129 | `<alloc::raw_vec::RawVec<usize>>::grow_one @verifier` | 15 | A | Table/Runtime `growOne_usize`; with memcpy: Table/RuntimeP8P1 `growOne_usize` | env |
| 141 | `<alloc::vec::Vec<core::option::Option<verifier::field::E>> as alloc...` | 74 | C | Spec/Keccak/PointSome (`verify_layer`'s `point.map some`) | - |
| 142 | `core::array::try_from_fn::<core::ops::try_trait::NeverShortCircuit<...` | 110 | C | Spec/Keccak/LaneWeights (`laneWeights`, `nextWeightsRust`'s lanes) | - |
| 143 | `<alloc::vec::Vec<verifier::field::E> as alloc::vec::spec_from_iter_...` | 106 | C | Spec/Keccak/NextWeights (`products`, `Model.nextWeightsRust` at the image's range) | - |
| 147 | `<alloc::raw_vec::RawVec<(alloc::vec::Vec<verifier::field::E>, alloc...` | 15 | A | Table/Runtime `growOne_vecEVecE`; with memcpy: Table/RuntimeP8P1 `growOne_vecEVecE` | env |
| 153 | `<[usize; 2]>::try_map::<core::ops::try_trait::NeverShortCircuit<ver...` | 114 | D | - | - |
| 154 | `<alloc::vec::Vec<verifier::bus::ColumnClaim> as core::convert::From...` | 28 | D | - | - |
| 159 | `<verifier::layout::Form as alloc::vec::spec_from_elem::SpecFromElem...` | 188 | D | - | - |
| 160 | `<alloc::vec::Vec<verifier::layout::Form> as alloc::vec::spec_from_e...` | 75 | D | - | - |
| 165 | `<alloc::vec::Vec<usize> as core::clone::Clone>::clone @verifier` | 49 | A | Table/LayoutP8P5c `LayoutP8P5c.cloneUsizeW` (windowed, from the functional total `LayoutP8P5c.cloneUsizeF`, `Proof/Runtime/CloneUsizeF`: `CloneT`'s total contract with the source's words `ws` copied into the result's buffer; the source apart from the result's slot, which is written before `memcpy` reads the source) | env |
| 166 | `<alloc::raw_vec::RawVec<(alloc::vec::Vec<usize>, verifier::field::E...` | 15 | A | Table/Runtime `growOne_vecUsizeE`; with memcpy: Table/RuntimeP8P1 `growOne_vecUsizeE` | env |
| 168 | `<alloc::vec::Vec<verifier::layout::Form> as core::clone::Clone>::cl...` | 142 | D | - | - |
| 169 | `<alloc::vec::Vec<verifier::layout::Form>>::reserve @verifier` | 10 | A | Table/AllocP8P1 `reserveForm` | env |
| 171 | `<core::iter::adapters::GenericShunt<core::iter::adapters::map::Map<...` | 62 | D | - | - |
| 172 | `<core::iter::adapters::GenericShunt<core::iter::adapters::map::Map<...` | 39 | D | - | - |
| 173 | `<alloc::vec::Vec<usize>>::reserve @verifier` | 10 | A | Table/AllocP8P1 `reserveUsize` | env |
| 176 | `<alloc::vec::Vec<verifier::layout::BusBlock>>::extend_trusted::<cor...` | 73 | D | - | - |
| 178 | `<alloc::vec::Vec<verifier::layout::BusBlock>>::reserve @verifier` | 10 | A | Table/AllocP8P1 `reserveBusBlock` | env |
| 183 | `<core::iter::adapters::GenericShunt<core::iter::adapters::map::Map<...` | 78 | D | - | - |
| 199 | `<[&[verifier::layout::Form]] as alloc::slice::Concat<verifier::layo...` | 80 | A | Table/LayoutP8P5g `concatFormW` (windowed, from the functional total `concatFormF`, `Proof/Layout/ConcatFormF`: `ConcatFormT`'s four parts with `spec_extend` taken by its functional contract (`SEPreF`, `SEPostF`, the source `SrcIn` with region `[0, NEXT at entry)`, below the spare slots); the vector at `sp + 8` holding the `Form`s pushed so far, each `FormIn` above its buffer (`AccV`, `accV_step`); the three slices holding `fs0`, `fs1`, `fs2`, buffers below `NEXT` (`SliceV`); the result `CoordsIn [NEXT at entry, NEXT)` of `fs0 ++ fs1 ++ fs2`; its caller `counted` discharges `SliceV` in Lean) | env; data: isize::MAX / 24, isize::MAX / 40 |
| 201 | `<alloc::raw_vec::RawVec<alloc::vec::Vec<verifier::layout::Form>>>::...` | 15 | A | Table/Runtime `growOne_vecForm`; with memcpy: Table/RuntimeP8P1 `growOne_vecForm` | env |
| 202 | `<alloc::vec::Vec<verifier::layout::Form> as alloc::vec::spec_extend...` | 127 | A | Table/LayoutP8P5g `specExtendFormW` (windowed, from the functional total `specExtendFormF`, `Proof/Layout/SpecExtendFormF`: `SpecExtendFormT`'s run with each part carrying the clones done (`SpecExtendFormVals.DoneF`, `FormIn [NEXT at entry, H)`) and the terms cloned (`TermsF`, monomials' buffers above the terms' block), monomials by `CloneUsizeF`; the source `fs` `FormIn [lo, hi)` below `NEXT` and apart from the spare slots (`SrcIn`); the new elements hold `fs`, `FormIn [NEXT at entry, NEXT)`; `concat` and `bytecode` discharge `SrcIn` in Lean) | env; data: isize::MAX / 40 |
| 206 | `<[core::mem::maybe_uninit::MaybeUninit<verifier::layout::Form>] as ...` | 1 | D | - | - |
| 212 | `<core::iter::adapters::GenericShunt<core::iter::adapters::map::Map<...` | 35 | A | Table/TranscriptP8P2g `scalarsIter` (ScalarsIter.spec, windows-free; `Proof/Transcript/ScalarsIterP`, over Table/TranscriptP8P2b `nextScalar`) | keccak tables (`hd`) |
| 221 | `<alloc::raw_vec::RawVec<(verifier::field::K, alloc::vec::Vec<u16>)>...` | 15 | A | Table/Runtime `growOne_kVecU16`; with memcpy: Table/RuntimeP8P1 `growOne_kVecU16` | env |
| 222 | `<alloc::raw_vec::RawVec<u16>>::grow_one @verifier` | 15 | A | Table/Runtime `growOne_u16`; with memcpy: Table/RuntimeP8P1 `growOne_u16` | env |

### Entry, guest, C memory (A 9/63, C 5/812)

| # | function | instr | class | where | remaining hypotheses |
| --- | --- | --- | --- | --- | --- |
| 0 | `_start` | 10 | A | Final/Start `ok`, at the image in Final/End `rv64_sound` | MainSpec (7) |
| 1 | `verifier_rv64::halt` | 4 | A | Table/Runtime `halt` | none |
| 2 | `__rustc::rust_begin_unwind` | 2 | A | Table/Runtime `rustBeginUnwind` | none |
| 4 | `<verifier_rv64::Input>::word` | 12 | A | Table/Runtime `inputWord`; keeping `NEXT`: Table/RuntimeP8P2c `inputWordN` (`InputWordSpecN`) | none |
| 5 | `<verifier_rv64::Input>::digest` | 92 | A | Table/RuntimeP8P2c `inputDigestS` (the corrected `InputDigestSpecS`, Spec/Runtime/InputStack; `Proof/Runtime/InputDigestP`); the first `InputDigestSpec`'s frame keeps its own stack and its reader may lie in that stack | none |
| 6 | `<verifier_rv64::Bump as core::alloc::global::GlobalAlloc>::alloc` | 17 | A | Table/Runtime `alloc` | env |
| 7 | `main` | 287 | C | MainSpec (Final/MainSpec); partial proof: Proof/Walk/Main{Base,Entry,Stream}. Obligation (argued, track P2e): at `verify_execution` (step 250) the decoded proof at `sp + 0xb8` has its leaves aligned (`ProofAl`, Spec/Transcript/LeafAligned): each leaf's buffer is `try_allocate_in`'s result at step 182 (alignment `8`, `TryAllocRv64Post`), a fresh block at a multiple of 8 or, for no words, the pointer `8`; or shorter, the copy loop's `sd` stores would trap on a misaligned buffer | - |
| 223 | `compiler_builtins::mem::memcpy` | 127 | A | Table/RuntimeP8P1 `builtinMemcpy` | none |
| 224 | `compiler_builtins::mem::memset` | 38 | A | MemsetSpec false (a destination at `NEXT` or in the static data); MemsetSpecO (Spec/Runtime/MemsetOwned): Table/RuntimeP8P1 `builtinMemset` | none |
| 225 | `compiler_builtins::mem::memmove` | 268 | A | Table/RuntimeP8P1 `builtinMemmove` | none |
| 226 | `memcmp` | 12 | A | Table/Runtime `memcmp` | none |
| 227 | `memcpy` | 2 | A | Table/Runtime `memcpy`; Table/RuntimeP8P1 `memcpy` | none |
| 228 | `memmove` | 2 | A | Table/Runtime `memmove`; Table/RuntimeP8P1 `memmove` | none |
| 229 | `memset` | 2 | A | Table/Runtime `memset`; over MemsetSpecO: Table/RuntimeP8P1 `memset` | none |

### Verifier (lib.rs) (A 2/85, C 4/996)

| # | function | instr | class | where | remaining hypotheses |
| --- | --- | --- | --- | --- | --- |
| 42 | `verifier::walk` | 762 | C | Spec/Walk/Execution; Execution.spec does not follow from the aligned callee contracts (track P2e: `ProofBodyAt` asks no leaf alignment, which `Root.specAl` needs); whether it is false is open (an unaligned leaf traps at `ext_row`'s first load before any `Ok`, review W8 P2e R1-1); the aligned route proves Execution.specAl (Spec/Walk/ExecutionAl: `Pre` and `ProofAl` of the proof at `a3`), whose new conjunct `main` discharges (row 7) | - |
| 47 | `verifier::read_ood` | 50 | A | Table/WhirP8P2g `readOod` (readOodSpec, windows-free; `Proof/Whir/ReadOodP`, over Table/TranscriptP8P2b `grindCheck`, `samples`, `nextScalar`) | keccak tables (`hd`), env (`hnext`, `hend`) |
| 66 | `verifier::verify_stacked_opening` | 101 | C | Spec/Whir/StackedOpening spec (false: writes the root); specR (Spec/Whir/StackedOpeningR) is false too on an unaligned nonempty leaf (argued, track P2e: it reaches `Transcript::merkle` through `TranscriptAt`); use specAl (Spec/Whir/StackedOpeningAl: `PreR` and `TranscriptAl`) | - |
| 88 | `verifier::verify_stacked_opening::{closure#1} @verifier` | 83 | A | Table/WhirP8P3g `evaluateBasisW` (windowed, `StackedOpening.BasisPre` with `EvaluateBasisT.PreT`, from the functional total `evaluateBasisF`, `Proof/Whir/EvaluateBasisW`, over `stackWeightEvaluateF` and `DotT2.dotOwn`; post `StackedOpening.BasisPost`); the first `basisSpec` stays unproved | env; clmul table |
| 99 | `<verifier::StackWeight>::evaluate` | 83 | A | Table/WhirP8P3c `stackWeightEvaluateW` (windowed, `StackWeight.Pre` with `StackWeightEvaluateT.PreT`, from the functional total `stackWeightEvaluateF`, `Proof/Whir/StackWeightEvaluateW`); Table/Whir `stackWeightEvaluate` (windows-free) takes `RingWeight.spec`, false (argued), so it is vacuous | env; clmul table |
| 214 | `verifier::verify_execution` | 2 | A | Table/Walk `verifyExecution` (over walk's Execution.spec, which the aligned route does not prove: re-instantiate over Execution.specAl, row 42) | walk (42) |

### Verifier.Bus (A 2/55, C 2/1466, D 4/806)

| # | function | instr | class | where | remaining hypotheses |
| --- | --- | --- | --- | --- | --- |
| 48 | `verifier::bus::verify_bus_balance` | 949 | C | Spec/Bus/VerifyBusBalance (unprovable: no `ProofSafe`, reads apart from writes missing); use VerifyBusBalance.specR (Spec/Bus/BusR) | - |
| 54 | `verifier::bus::table_sumcheck` | 517 | C | Spec/Bus/TableSumcheck (unprovable: no `ProofSafe`, transcript may overlap the stack arguments); use TableSumcheck.specR (Spec/Bus/BusR) | - |
| 130 | `<verifier::bus::ColumnClaim>::on_stack` | 45 | A | Table/Bus `onStack` | stack_point (131) |
| 150 | `verifier::bus::bus_layout` | 147 | D | - | - |
| 151 | `verifier::bus::bus_grinding_bits` | 10 | A | Table/Bus `busGrindingBits` | none |
| 152 | `verifier::bus::verify_gkr_grand_products` | 462 | D | - | - |
| 155 | `verifier::bus::verify_bus_balance::{closure#0} @verifier` | 52 | D | - | - |
| 158 | `verifier::bus::verify_bus_balance::{closure#2} @verifier` | 145 | D | - | - |

### Verifier.Bytecode (A 1/287, C 3/349, D 3/421)

| # | function | instr | class | where | remaining hypotheses |
| --- | --- | --- | --- | --- | --- |
| 161 | `<verifier::bytecode::Bytecode>::evaluate` | 72 | C | Spec/Bytecode/Evaluate | - |
| 215 | `<verifier::bytecode::Bytecode>::new` | 147 | C | Spec/Bytecode/New | - |
| 216 | `verifier::bytecode::is_valid_encoding_of_a_leanisa_program` | 287 | A | Table/Bytecode `isValidEncoding` | none |
| 217 | `verifier::bytecode::block_members` | 123 | D | - | - |
| 218 | `verifier::bytecode::group_by_word` | 193 | D | - | - |
| 219 | `verifier::bytecode::counting_sort::<usize, verifier::bytecode::bloc...` | 130 | C | Spec/Bytecode/CountingSortUsize; partial proof: two loops (Proof/Bytecode/CountingSortUsize); use CountingSortUsize.specR (Spec/Bytecode/CountingSortUsizeR): slot in the frame | - |
| 220 | `verifier::bytecode::counting_sort::<(u64, u16), verifier::bytecode:...` | 105 | D | - | - |

### Verifier.Field (A 11/933, C 3/345, D 10/557)

| # | function | instr | class | where | remaining hypotheses |
| --- | --- | --- | --- | --- | --- |
| 18 | `<verifier::field::E>::sum::<core::iter::adapters::map::Map<core::it...` | 62 | A | Table/FieldP8P3 `eSumNovelW` (windowed, from `eSumNovelF`, `Proof/Field/ESumNovelW`) | clmul table |
| 19 | `verifier::field::base_mul` | 8 | A | Table/Field `baseMul` | clmul table |
| 20 | `verifier::field::clmul` | 156 | A | Table/Field `clmul` | clmul table |
| 21 | `verifier::field::reduce` | 14 | A | Table/Field `reduce` | none |
| 22 | `verifier::field::clmul_low` | 72 | A | Table/Field `clmulLow` | clmul table |
| 23 | `<verifier::field::E>::sum::<core::iter::adapters::map::Map<core::it...` | 67 | D | - | - |
| 24 | `<verifier::field::E>::sum::<core::iter::adapters::map::Map<core::sl...` | 60 | A | Table/FieldP8P3 `eSumBlockW` (windowed, from `eSumBlockF`, `Proof/Field/ESumBlockW`; the inner sum through `eSumU16F`) | clmul table |
| 25 | `<verifier::field::E as core::ops::arith::Mul>::mul` | 61 | A | Table/Field `eMul` | clmul table |
| 26 | `<verifier::field::E>::sum::<core::iter::adapters::map::Map<core::sl...` | 30 | A | Table/FieldP8P3 `eSumU16W` (windowed, from the functional total `eSumU16F`, `Proof/Field/ESumU16W`) | none |
| 27 | `<verifier::field::E>::sum::<core::iter::adapters::map::Map<core::it...` | 79 | A | Table/FieldP8P3 `eSumLaneW` (windowed, from `eSumLaneF`, `Proof/Field/ESumLaneW`; the sum where every `dot` has a value) | clmul table; the caller owes `lacc`'s relation to `atLocalRust` and the zip length word `n = 25` |
| 29 | `<verifier::field::E>::sum::<core::iter::adapters::map::Map<core::it...` | 51 | A | Table/FieldP8P3 `eSumProjectW` (windowed, from `eSumProjectF`, `Proof/Field/ESumProjectW`) | data: RMFE_PROJECT table (InData) |
| 30 | `<verifier::field::E>::sum::<core::iter::adapters::map::Map<core::it...` | 36 | A | Table/FieldP8P3 `eSumEmbedBitsW` (`Spec/Field/ESumBits`'s contract windowed, with the safety precondition; from `eSumEmbedBitsF`, `Proof/Field/ESumEmbedBitsW`; `ESumBits.spec` itself, windows-free, is not proved) | none |
| 31 | `<verifier::field::E>::sum::<core::iter::adapters::map::Map<core::it...` | 35 | A | Table/FieldP8P3 `eSumRcBitsW` (windowed, from `eSumRcBitsF`, `Proof/Field/ESumRcBitsW`) | none |
| 32 | `<verifier::field::E>::sum::<core::iter::adapters::map::Map<core::op...` | 69 | A | Table/FieldP8P3 `eSumRangeW` (windowed, from `eSumRangeF`, `Proof/Field/ESumRangeW`; the inner sum through `eSumProjectF`) | clmul table; data: RMFE_PROJECT table (InData) |
| 33 | `<verifier::field::E>::sum::<core::iter::adapters::map::Map<core::sl...` | 72 | A | Table/FieldP8P3 `eSumFormW` (windowed, from `eSumFormF`, `Proof/Field/ESumFormW`); second contract with empty monomials unowned: Table/LayoutP8P5 `eSumFormWE` (`Proof/Field/ESumFormWE`), the one its callers use | clmul table |
| 34 | `<verifier::field::E>::sum::<core::iter::adapters::chain::Chain<allo...` | 32 | A | Table/FieldP8P3 `sumChainW` (windowed, from `sumChainF`, `Proof/Field/SumChainW`) | none |
| 35 | `<verifier::field::E>::sum::<core::iter::adapters::copied::Copied<co...` | 19 | A | Table/Field `eSumCopied` | none |
| 53 | `verifier::field::powers` | 87 | A | Table/FieldP8P0 `powersW` (windowed, `Proof/Bridge/PowersW`, of `Spec/Field/Powers`'s post) | env; clmul table |
| 95 | `<verifier::field::Scaled>::mul` | 177 | A | Table/Field `scaledMul` | none |
| 96 | `<verifier::field::Scaled>::new` | 222 | C | Spec/Field/Scaled newSpec | - |
| 104 | `<verifier::field::E>::square` | 36 | A | Table/Field `eSquare` | none |
| 105 | `verifier::field::spread` | 54 | A | Table/Field `spread` | none |
| 127 | `<verifier::field::K>::inv` | 291 | A | Table/Field `kInv` | clmul table |
| 170 | `<verifier::field::E>::pow` | 45 | A | Table/Field `ePow` | clmul table |

### Verifier.Hash (A 3/83, C 3/957)

| # | function | instr | class | where | remaining hypotheses |
| --- | --- | --- | --- | --- | --- |
| 46 | `<verifier::hash::Digest>::from_halves` | 61 | A | Table/Hash `digestFromHalves` | none |
| 56 | `<verifier::hash::Digest>::halves` | 19 | A | Table/Hash `digestHalves`; with memcpy: Table/HashP8P1 `digestHalves` | none |
| 114 | `verifier::hash::keccak_f` | 391 | A | Table/HashP8P2b `keccakF` (windows-free `KeccakF.spec`, `Proof/Hash/KeccakFP/`); keeping `NEXT`: Table/HashP8P2c `keccakFN` (`KeccakF.specN`, also over `env`'s `hnext`); windowed: Table/HashP8P2 `keccakFW`, from the functional total contract `keccakFT2` (`Proof/Hash/KeccakF/`) | keccak tables (`Final/EnvFacts` `hk`); `hnext` for `keccakFN` |
| 122 | `verifier::hash::keccak_hash` | 136 | A | Table/HashP8P2c `keccakHashS` (the corrected `KeccakHash.specS`, Spec/Hash/DigestStack; `Proof/Hash/KeccakHashP/`); `KeccakHash.spec` is false (Table/DigestScratch); empty data anywhere: Table/MerkleP8P2d `keccakHashE` (`KeccakHash.specE`, Spec/Hash/DigestEmpty; `KeccakHashP.okE`) | keccak tables (`hk`), env (`hnext`) |
| 123 | `verifier::hash::xor_block` | 430 | A | Table/HashP8P2 `xorBlock`, under the corrected contract `XorBlock.specR` (`Spec/Hash/XorBlockR`, the block `Owned`; `XorBlock.spec` is false: `Table/XorBlockScratch`); keeping `NEXT`: Table/HashP8P2c `xorBlockN` (`XorBlock.specRN`) | none |
| 144 | `<verifier::hash::Digest>::words` | 3 | A | Table/HashP8P1 `digestWords` (windows-free, with memcpy proved); Table/HashP8P2 `digestWordsW` (windowed, `Proof/Bridge/DigestWordsW`); Table/Hash `digestWords` (over memcpy (223)) | none |

### Verifier.Keccak (A 1/196, C 1/132, D 3/1315)

| # | function | instr | class | where | remaining hypotheses |
| --- | --- | --- | --- | --- | --- |
| 36 | `verifier::keccak::linear_transpose::<verifier::field::E> @verifier` | 196 | A | Table/Keccak `linearTranspose`; over MemsetSpecO, with reserve: Table/KeccakP8P1 `linearTranspose` | env; data: pi, rho, magic tables (the old theorem also memset (224, the false MemsetSpec), Vec<E>::reserve (38)) |
| 60 | `verifier::keccak::verify_keccak` | 626 | D | - | - |
| 138 | `verifier::keccak::verify_layer` | 481 | D | - | - |
| 139 | `verifier::keccak::open` | 208 | D | - | - |
| 140 | `verifier::keccak::instance_weights` | 132 | A | Table/KeccakP8P2i `instanceWeightsW` (windowed, `InstanceWeights.Pre` with `InstanceWeightsT.PreT`, from the functional total `instanceWeightsF`, `Proof/Keccak/InstanceWeightsW`, post `InstanceWeightsT.PostT` and `InstanceWeights.Post`); the first `InstanceWeights.spec` stays unproved | env; clmul table; data: `RMFE_EMBED` |

### Verifier.Layout (A 11/194, C 1/509, D 28/3131)

| # | function | instr | class | where | remaining hypotheses |
| --- | --- | --- | --- | --- | --- |
| 45 | `verifier::layout::build_layout` | 509 | C | Spec/Layout/BuildLayout; use BuildLayout.specR (Spec/Layout/BuildLayoutR): slot in the frame | - |
| 49 | `<verifier::layout::Table>::n_constraints` | 11 | A | Table/Layout `nConstraints` | data: n_constraints table |
| 57 | `<verifier::layout::Layout>::committed` | 21 | A | Table/Layout `committed` | none |
| 145 | `<verifier::layout::Table>::constraints` | 11 | A | Table/LayoutP8P5 `constraintsW` (windowed, from the functional total `constraintsF`, `Proof/Layout/ConstraintsW`: a new vector of `Model.TableRust.constraints`; for opcode `4` the columns owned) | env; clmul table |
| 146 | `<verifier::layout::Form>::evaluate` | 16 | A | Table/LayoutP8P5 `formEvaluateWE` (windowed, from the functional total `formEvaluateFE`, `Proof/Layout/FormEvaluateWE`, over the sum's second contract `eSumFormFE`, `Proof/Field/ESumFormWE`: the value `Model.eSum (ts.map (tval cs))`, which is `Model.formEvaluateRust` in limbs for monomial indices below `2^64` (`Proof/Field/ESumFormModel.eSum_tval_eq`; a form-index invariant over the Model's form builders is owed to discharge that bound); the terms' values (`TermDataE`: an empty monomial's pointer unconstrained, a non-empty one owned) and the column owned (non-empty at both sites, its length a table width); the first contract `formEvaluateW` over P3's `eSumFormF` asks every monomial owned, which no caller fact gives for an empty one) | clmul table |
| 148 | `verifier::layout::jump_constraints` | 67 | A | Table/LayoutP8P5 `jumpConstraintsW` (windowed, from the functional total `jumpConstraintsF`, `Proof/Layout/JumpConstraintsW`: a new vector of `Model.jumpConstraintsRust`'s two constraints; the columns owned) | env; clmul table |
| 157 | `verifier::layout::gpow` | 2 | A | Table/Layout `gpow` | clmul table (via E::pow) |
| 162 | `verifier::layout::constant` | 14 | A | Table/Layout `constant`; `self` value Table/LayoutP8P5d `constantSelfW` (from `constantSelfF`, `Proof/Layout/ColF.constantF`: `LayoutT.constant`'s `FormIn` with its empty monomial is `AddScaledVals.SelfV`; env) | none |
| 163 | `<verifier::layout::Form>::add_scaled` | 177 | A | Table/LayoutP8P5c `addScaledW` (windowed, from the functional total `addScaledF`, `Proof/Layout/AddScaledF` over `AddScaledVals` and `AddScaledSearchF`: `self` holding `f`'s terms (`AddScaledVals.SelfV`: `FormIn` in `[lo, NEXT)`, each monomial's indices below `2^64` and its words apart from `self`'s header and terms' buffer) holds `Model.addScaledRust f ⟨os⟩ w` at the return; `other`'s terms `os` in a region below `NEXT` apart from `self`'s header and entry buffer (`OthV`), the weight's limbs in `a3`, `a4`; over `cloneUsizeF`; owed by `verify_bus_balance`'s sites 725 and 740: `SelfV` (with `Sep`) of `self` and `OthV` of `other`, from the `Form` builders) | env; clmul table |
| 167 | `<verifier::layout::Form>::term` | 35 | A | Table/Layout `term`; windowed Table/LayoutP8P5b `termW` (from the total contract `LayoutT.term`, restated as `termF`, whose post is already `Term.Post`; precondition `Term.Pre` and `TermT.TermWin`); `self` value Table/LayoutP8P5d `termSelfW` (from `termSelfF`, `Proof/Layout/TermF.totalF`: `TermT.total` re-run, the result `AddScaledVals.SelfV`, for a monomial with indices below `2^64`) | env |
| 175 | `verifier::layout::tables` | 222 | D | - | - |
| 177 | `<verifier::layout::Table>::count_columns` | 12 | A | Table/Layout `countColumns` | data: count_columns table |
| 179 | `verifier::layout::col` | 34 | A | Table/Layout `col`; `self` value Table/LayoutP8P5d `colSelfW` (from `colSelfF`, `Proof/Layout/ColF.colF`: `ColT.total` re-run over `termSelfF`; env, clmul table) | clmul table (via E::pow) |
| 180 | `verifier::layout::keccak_shape` | 7 | A | Table/Layout `keccakShape` | none |
| 181 | `verifier::layout::column_kappas` | 159 | A | Table/LayoutP8P5b `columnKappasW` (windowed, from the functional total `columnKappasF`, `Proof/Layout/ColumnKappasW`: `ColumnKappasT`'s post with the length and the elements as `usize`s, `ColumnKappasVals.kapsOf` of the tables' opcodes, which is `Model.columnKappasRust` (`columnKappasRust_eq`); precondition the total one, the opcodes at word 72 of each table, tables and heights apart from `sret`; `try_allocate_in` by its total and partial contracts together, for the zeroed block) | env, `TABLE_WIDTHS` (`EnvFacts.hck`) |
| 182 | `verifier::layout::stack` | 126 | D | - | - |
| 184 | `verifier::layout::qkeccak_slot` | 12 | A | Table/Layout `qkeccakSlot`; windowed Table/LayoutP8P5b `qkeccakSlotW` (from the total contract `LayoutLeafT.qkeccakSlot`, whose post is already the partial one, restated as `qkeccakSlotF`) | none |
| 185 | `verifier::layout::is_output_lane` | 3 | A | Table/Layout `isOutputLane`; windowed Table/LayoutP8P5b `isOutputLaneW` (from the total contract `LayoutLeafT.isOutputLane`, whose post is already the partial one, restated as `isOutputLaneF`) | none |
| 186 | `verifier::layout::stacked_blocks` | 90 | A | Table/LayoutP8P5b `stackedBlocksW` (windowed, from the functional total `stackedBlocksF`, `Proof/Layout/StackedBlocksW`: `StackedBlocksT`'s post with the length and the elements as `usize`s, `Model.stackedBlocksRust columns`; precondition the total one) | env |
| 187 | `verifier::layout::flushes_keccak` | 370 | D | - | - |
| 188 | `verifier::layout::flushes_arith` | 261 | D | - | - |
| 189 | `verifier::layout::flushes_set` | 111 | A | Table/LayoutP8P5i `flushesSetW` (windowed, from the functional total `flushesSetF`, `Proof/Layout/FlushesSetF`: `FlushesSetT`'s parts with `state_step` by `StateStepF` and `StateStepFootT` (`SSPreF`, `SSPostF`), `bytecode` by `BytecodeF` (`BCPreF`, `BCPostF`), `memory_cols` by `MemoryColsF` and `MemoryColsFootT` (`MCPreF`, `MCPostF`); the `Flushes`' value from `Flushes::default()` (`FlushesInBuild.flushesIn_default`) carried from `state_step` to `bytecode` as of `NEXT` after `state_step` (`FlushesInBuild.FlIn`, `fl_call`), across the block `alloc` returns and the builders and copies into it; the five operands' values from their builders' posts kept across the later builders (`fv_call`) and copied into the block, `bytecode`'s `SliceV` (`cpb_vals`); the product's value; the columns the static array's words (`DataRef.Words`) in the static data between the heap's end and `NEXT`'s word (`ColsKept`, a link fact checked by `decide` at the image); the result moved to `sret` (`fin_flushes`); `sret` holds `Model.flushesSetRust` (`fl_eq`), and `PostT`; owed by its caller `tables`) | env; clmul table; data: its two columns, `bytecode`'s bound, isize::MAX / 24, isize::MAX / 40 |
| 190 | `verifier::layout::flushes_deref` | 223 | D | - | - |
| 191 | `verifier::layout::flushes_jump` | 199 | D | - | - |
| 192 | `verifier::layout::prod` | 43 | A | Table/Layout `prod`; `self` value Table/LayoutP8P5d `prodSelfW` (from `prodSelfF`, `Proof/Layout/ProdF.prodF`: `ProdT.total` re-run over `termSelfF`; env, clmul table) | clmul table (via E::pow) |
| 193 | `<verifier::layout::Form as core::ops::arith::Add>::add` | 25 | A | Table/LayoutP8P5c `formAddW` (windowed, from the functional total `formAddF`, `Proof/Layout/FormAddF`: `FormAddT`'s run over `addScaledF` with the weight `ONE`; `self` (`a1`) holding `f`'s terms (`SelfV`), `other`'s terms `os` (`OthV`); the result's slot holds `Model.addRust f ⟨os⟩`, `self`'s value moved with its header; owed by every caller (`memory_if`, `flushes_arith`, `flushes_jump`, the `Form::sum`s): `SelfV` of `self` and `OthV` of `other`) | env; clmul table |
| 194 | `<verifier::layout::Flushes>::state_derived` | 82 | A | Table/LayoutP8P5f `stateDerivedW` (windowed, from the functional total `stateDerivedF`, `Proof/Layout/StateDerivedF`: `StateDerivedT`'s three segments with `pair` taken with its `Form` and its functional contract (`pairF_of`, over `pairF`); `self` holding `fl` (`PairW.FlushesIn`), kept until `pair` (`flushesIn_keep`); `npc`, `nfp` holding `fn`, `fp` in `[lo, NEXT)` above both of `self`'s buffers (`ArgsIn`); the pushed vector `[constant(1), npc, nfp]` held in `[lo, NEXT)` (`blk1F`, `PushV`), the pulled `[constant(1), col(0, 0), col(1, 0)]` in the second block's region (`blk2F`, `pairF_pre`); `self` holds `Model.FlushesRust.stateDerived fl 0 1 fn fp`; owed by its caller `flushes_jump`: `ArgsIn` (the two `Form`s built after `self`'s buffers), met by `state_step` in Lean) | env; clmul table |
| 195 | `<verifier::layout::Flushes>::bytecode` | 117 | A | Table/LayoutP8P5h `bytecodeW` (windowed, from the functional total `bytecodeF`, `Proof/Layout/BytecodeF`: `BytecodeT`'s run with both `spec_extend`s taken by `SpecExtendFormF` in one contract whose source the vector's length chooses (`SEPreS`, `SEPostS`, `se_specS`), the vector holding the `Form`s pushed so far above its buffer (`ConcatFormF.AccV`, `accV_stepT`), and `counted` by `CountedF` and `CountedFootT` together (`KPre2`, `KPost2`, `kvals`); `self` holding `fl`, `operands` holding `ops` with every buffer below `NEXT`; `self` holds `Model.FlushesRust.bytecode fl 0 count opcode ops` (the binary inlines `pc = 0`), and `BytecodeT.PostT`; `flushes_set` discharges its precondition in Lean; owed by its other callers (`flushes_arith`, `flushes_deref`, `flushes_jump`, `flushes_keccak`): `FlushesIn`, the operands' `SliceV`) | env; clmul table; data: its bound, isize::MAX / 24, isize::MAX / 40 |
| 196 | `<verifier::layout::Flushes>::memory_cols` | 85 | A | Table/LayoutP8P5g `memoryColsW` (windowed, from the functional total `memoryColsF`, `Proof/Layout/MemoryColsF`: `MemoryColsT`'s run with `memory` taken by `MemoryF` (`MPreF`, `MPostF`) at the Model's limbs (`valsM`, `valsM_one`, `valsM_two`), the array at `sp` holding them on either branch (`finA_vals`, `finB_vals`), the columns' words read through the frame (`col_word`); `self` holding `fl`, `address` holding `addr` with buffers below `NEXT`, `count`'s value `c`, `columns` holding the words `cols` where no call writes them, below `NEXT`, in a caller's frame or in the static data (`ColsKept`; the callers pass static arrays); `self` holds `Model.FlushesRust.memoryCols fl addr count (cols.map toNat)`; `flushes_set` discharges its precondition in Lean (`ColsKept` by the static data's place); owed by its other callers) | env; clmul table; data: isize::MAX / 24, isize::MAX / 40 |
| 197 | `<verifier::layout::Flushes>::memory` | 41 | A | Table/LayoutP8P5g `memoryW` (windowed, from the functional total `memoryF`, `Proof/Layout/MemoryF`: `MemoryT`'s run with `counted` taken by `CountedF` (`KPreF`, `KPostF`): the prefix `[constant(SEP_MEM), address]` (`SEP_MEM` the generator, `gen_eq`) and the counter `col(count, 1)` (`vals_pre`); `self` holding `fl`, `address` and `values` holding `addr` and `vals` with every buffer below `NEXT`, `count`'s value `c`; `self` holds `Model.FlushesRust.memory fl addr count vals`; `memory_cols` discharges its precondition in Lean; owed by `flushes_arith`, `flushes_deref`, `flushes_keccak`) | env; clmul table; data: isize::MAX / 24, isize::MAX / 40 |
| 198 | `<verifier::layout::Flushes>::counted` | 65 | A | Table/LayoutP8P5g `countedW` (windowed, from the functional total `countedF`, `Proof/Layout/CountedF`: `CountedT`'s three parts with `concat` taken by `ConcatFormF` (`CPreF`, `CPostF`; slices from the arguments moved into the frame, `pre_call1F`, `pre_call2F`) and `pair` by `PPreF`/`PPostF` (`pairF_of`, over `pairF`); `self` holding `fl` (`PairW.FlushesIn`), `a`, `form`, `b` holding `pre`, `counter`, `suffix` with every buffer below `NEXT` (`ArgsV`); the pushed and pulled vectors `CoordsIn [NEXT at entry, NEXT)`, held above `self`'s buffers (`pairF_vals`); `self` holds `Model.FlushesRust.counted fl pre counter col suffix`; discharged in Lean at `memory`, `memory_if` and `bytecode`) | env; clmul table; data: isize::MAX / 24, isize::MAX / 40 |
| 200 | `<verifier::layout::Flushes>::pair` | 54 | A | Table/LayoutP8P5b `pairW` (windowed, from the functional total `pairF`, `Proof/Layout/PairW`, derived from `PairT`'s total contract: `self` holding the Model's `Flushes` `fl` (`FlushesIn`, each coordinate vector `FormInKeep.CoordsIn` of its `Form`s in a region below `NEXT` apart from both buffers) holds `Model.FlushesRust.pair fl ps qs`) | env |
| 203 | `<verifier::layout::Form>::sum::<core::iter::adapters::chain::Chain<...` | 146 | A | Table/LayoutP8P5e `sumChainW` (windowed, from the functional total `sumChainF`, `Proof/Layout/SumChainF`: `SumChainT`'s run over `FormAddG.SpecG`, the running sum in registers a `self` value (`FormRegF.SelfR`) holding the elements before the cursor of the first iterator (`LInv1F`), then the first iterator's part and the second's (`LInv2F`), kept across the stores, the second iterator's copy and `partial_drop`; when a tag is `Some`, the iterator's elements hold `fs1` (three) or `fs2` (two) in `[lo2, hi2)` below `NEXT`, indices below `2^64` (`ValC`), carried across the copies (`after_cpV`, `after_cp2V`); `sret` holds `Model.formSumRust (chainV fs1 fs2 m a1)`, the two alive ranges in order; owed by its caller `flushes_deref`: `ValC` of the five forms it built) | env; clmul table |
| 204 | `<verifier::layout::Form>::sum::<[verifier::layout::Form; 3]> @verifier` | 63 | A | Table/LayoutP8P5d `sumArr3W` (windowed, from the functional total `sumArr3F`, `Proof/Layout/SumArr3F`: `SumArr3T`'s run over `add`'s functional contract with its ghosts chosen by the state (`Proof/Layout/FormAddG.SpecG`, over `selfV_unique`, `othV_unique`); the array's three `Form`s in a region `[lo2, hi2)` below `NEXT` with indices below `2^64` (`ArrV`); `sret` holds `Model.formSumRust [f0, f1, f2]` as a `self` value in `[NEXT at entry, NEXT)`; owed by its caller `flushes_deref`: `ArrV` of the three built forms, from the builders' `SelfV`) | env; clmul table |
| 205 | `<verifier::layout::Flushes>::state_step` | 23 | A | Table/LayoutP8P5f `stateStepW` (windowed, from the functional total `stateStepF`, `Proof/Layout/StateStepF`: `StateStepT`'s run over `stateDerivedF`, the two `col`s' `Form`s in `[NEXT at entry, NEXT)` above both of `self`'s buffers (`sdF_pre`); `self` holding `fl` holds `Model.FlushesRust.stateStep fl 0 1`; `flushes_set` discharges its precondition in Lean) | env; clmul table |
| 207 | `<verifier::layout::Form>::sum::<core::iter::adapters::map::Map<core...` | 84 | A | Table/LayoutP8P5d `sumMapW` (windowed, from the functional total `sumMapF`, `Proof/Layout/SumMapF`: `SumMapT`'s loop again over `prodAl` and `FormAddG.SpecG`, the running sum a `self` value holding the sum of the first `j` mapped triples (`LInvF`); the slice's triples `lane` wherever the static data hold (`SliceV`); `sret` holds `Model.formSumRust (mapF lane)`, `mapF` the triples mapped to `prodRust` of the template's two tables' words; owed by its caller `flushes_arith` (two sites): `SliceV` of its `TOWER_LANES` tables, from their `DataRef.InData`) | env; clmul table; the two tables in the static data |
| 208 | `verifier::layout::keccak_cell_lanes` | 59 | A | Table/LayoutP8P5 `keccakCellLanesW` (windowed, from the functional total `keccakCellLanesF`, `Proof/Layout/KeccakCellLanesW`: the thirteen cells' lanes, `Model.keccakCellLanesRust`) | none |
| 209 | `verifier::layout::layout_limb` | 117 | A | Table/LayoutP8P5e `layoutLimbW` (windowed, from the functional total `layoutLimbF`, `Proof/Layout/LayoutLimbF`: `LayoutLimbT`'s four paths with `col` and `prod` taken with both their aligned contract and their `self` value (`and_post`); the three optional products' values in the frame (`OptVal`) kept across each builder (`slot_v`) and moved into the option for the sum (`valF_ob`, over `sumFlatF`); each path's value from the branch conditions (`limbV_col`, `limbV_const`, `limbV_57`, `limbV_39`); each option's tag `0` or `1` (`PreF`); `sret` holds `Model.layoutLimbRust` of the registers' options (`limbV`) as a `self` value in `[NEXT at entry, NEXT)`; owed by its caller `flushes_keccak` (two sites): the lanes' tags `0` or `1`) | env; clmul table |
| 210 | `<verifier::layout::Flushes>::memory_if` | 68 | A | Table/LayoutP8P5h `memoryIfW` (windowed, from the functional total `memoryIfF`, `Proof/Layout/MemoryIfF`: `MemoryIfT`'s run with `col` and `prod` taken with their `self` values (`ColAF`, `ProdAF`), both `add`s by `FormAddG` at `lo = NEXT at entry` (`ex1`, `ex2`: `self` kept across the next `prod` by `selfV_thru`, its block below `other`'s region, `ex_of`), `counted` by `CountedF` with the counter `counter flag c` (`kc`) and the prefix `[constant(SEP_MEM), address]` (`kpre`); `self` holding `fl`, `flag` and `count` the numbers `flag` and `c`, `address` and `values` holding `addr` and `vals` with every buffer below `NEXT`; `self` holds `Model.FlushesRust.memoryIf fl flag addr count vals`; owed by its callers (`flushes_keccak`): `FlushesIn`, `address` and `values`' `FormIn`) | env; clmul table; data: isize::MAX / 24, isize::MAX / 40 |
| 211 | `<verifier::layout::Form>::sum::<core::iter::adapters::flatten::Flat...` | 70 | A | Table/LayoutP8P5e `sumFlatW` (windowed, from the functional total `sumFlatF`, `Proof/Layout/SumFlatF`: `SumFlatT`'s run over `FormAddG.SpecG`, the running sum in registers a `self` value (`FormRegF.SelfR`) holding the sum of the present elements before the cursor (`LInvF`); when the tag is `Some`, the three elements hold `os` (`FormRegF.OptV`: `None` the capacity `-1`, a `Form` in `[lo2, hi2)` below `NEXT`, indices below `2^64`; `ValF`), carried across the `memcpy` (`after_cpV`); `sret` holds `Model.formSumRust (flatV os m a1)`, the present `Form`s of the alive range or none; its caller `layout_limb` discharges `ValF` of the three optional forms it built in Lean, `LayoutLimbF.valF_ob`) | env; clmul table |

### Verifier.Merkle (C 3/308)

| # | function | instr | class | where | remaining hypotheses |
| --- | --- | --- | --- | --- | --- |
| 119 | `<verifier::merkle::MerklePath>::root` | 144 | A | Table/MerkleP8P2e `rootAl` (Root.specAl, Spec/Merkle/MerkleAligned; `Proof/Merkle/RootP`); Root.spec (Spec/Merkle/Merkle) and Root.specS (Spec/Merkle/MerkleStack) are false, through `hash_leaf`'s allocation, and Root.specA (Spec/Merkle/MerkleAlloc) through `hash_leaf`'s unaligned leaf (argued) | keccak tables (`hk`), env (`hnext`, `hend`) |
| 120 | `verifier::merkle::hash_leaf` | 53 | A | Table/MerkleP8P2d `hashLeafAl` (the corrected `HashLeaf.specAl`, Spec/Merkle/MerkleAligned: `specA`'s with a nonempty leaf aligned; `Proof/Merkle/HashLeafP`); HashLeaf.specS (Spec/Merkle/MerkleStack) is false on a nonempty leaf (it allocates the leaf's bytes, moving `NEXT`), and `specA` on a nonempty unaligned one (argued) | keccak tables (`hk`), env (`hnext`, `hend`) |
| 121 | `verifier::merkle::hash_pair` | 111 | A | Table/MerkleP8P2d `hashPairS` (the corrected `HashPair.specS`, Spec/Merkle/MerkleStack; `Proof/Merkle/HashPairP`); the first `HashPair.spec`'s frame keeps its own stack | keccak tables (`hk`), env (`hnext`) |

### Verifier.Multilinear (A 8/336, C 6/546)

| # | function | instr | class | where | remaining hypotheses |
| --- | --- | --- | --- | --- | --- |
| 28 | `verifier::multilinear::dot` | 44 | A | Table/Multilinear `dot`; over owned slices (`DotOwn.PreOwn`: frame slices, empty vectors): Table/MultilinearP8p4 `dotOwn` (Proof/Multilinear/DotOwn) | none (clmul table) |
| 59 | `verifier::multilinear::multilinear_eval::<verifier::field::K> @veri...` | 110 | C | Spec/Multilinear/MultilinearEvalK (unprovable); use MultilinearEvalKV.spec (Spec/Multilinear/MultilinearEvalKV): the two `K`s in `a1`, `a2` and the point's `E` in `a3`, `a4` by value | - |
| 90 | `verifier::multilinear::multilinear_eval::<verifier::field::E> @veri...` | 146 | C | Spec/Multilinear/MultilinearEvalE | - |
| 93 | `<verifier::multilinear::Scaler>::new` | 9 | A | Table/Multilinear `scalerNew` | Scaled::new (96) |
| 94 | `<verifier::multilinear::Scaler>::mul` | 17 | A | Table/Multilinear `scalerMul` | none |
| 98 | `verifier::multilinear::eq_eval` | 40 | A | Table/Field `eqEval`; over owned slices (`OwnSliceT.OwnSlice`): Table/MultilinearP8p4 `eqEvalOwn` (Proof/Multilinear/EqEvalOwn) | clmul table |
| 101 | `<verifier::multilinear::Placement>::eq_above` | 34 | A | Table/MultilinearP8P0 `eqAboveW` (windowed, `Proof/Bridge/EqAboveW`, of `Spec/Multilinear/EqAbove`'s post) | env; clmul table |
| 102 | `verifier::multilinear::selector_point` | 67 | A | Table/Multilinear `selectorPoint`; Table/MultilinearP8P1 `selectorPoint` | env |
| 108 | `verifier::multilinear::poly_eval` | 39 | A | Table/Multilinear `polyEval`; over owned slices (`OwnSliceT.OwnSlice`): Table/MultilinearP8p4 `polyEvalOwn` (Proof/Multilinear/PolyEvalOwn) | none |
| 131 | `<verifier::multilinear::Placement>::stack_point` | 32 | C | Spec/Multilinear/StackPoint | - |
| 137 | `verifier::multilinear::eq_kernel` | 102 | C | Spec/Multilinear/EqKernel (false: slot may overlap the point); use EqKernel.specR (Spec/Multilinear/EqKernelR) | - |
| 156 | `verifier::multilinear::index_mle` | 52 | A | Table/Multilinear `indexMle`; over owned slices (`OwnSliceT.OwnSlice`): Table/MultilinearP8p4 `indexMleOwn` (Proof/Multilinear/IndexMleOwn) | none |
| 164 | `verifier::multilinear::padding_weight` | 68 | A | Table/Multilinear `paddingWeight`; over owned slices (`OwnSliceT.OwnSlice`): Table/MultilinearP8p4 `paddingWeightOwn` (Proof/Multilinear/PaddingWeightOwn) | none |
| 174 | `verifier::multilinear::stack_offsets` | 122 | C | Spec/Multilinear/StackOffsets | - |

### Verifier.RingSwitch (A 3/69, C 4/408)

| # | function | instr | class | where | remaining hypotheses |
| --- | --- | --- | --- | --- | --- |
| 61 | `verifier::ring_switch::ring_switch` | 77 | C | Spec/Whir/RingSwitch switchSpec (unprovable: no `ProofSafe`); use switchSpecR (Spec/Whir/RingSwitchR) | - |
| 100 | `<verifier::ring_switch::RingWeight>::evaluate` | 10 | A | Table/WhirP8P3b `ringWeightEvaluateW` (windowed, `EvaluatePre` with `RingWeightEvaluateT.PreT`, from `ringWeightEvaluateF`, `Proof/Whir/RingWeightEvaluateW`); Table/Whir `ringWeightEvaluate` (windows-free) still takes `RingWeight.spec`, which is false (argued), so it is vacuous | env; clmul table |
| 103 | `verifier::ring_switch::ring_weight` | 106 | A | Table/WhirP8P3b `ringWeightW` (windowed, `RingWeight.Pre` with `RingWeightT.PreT` and `r` 8-byte aligned unless empty, from the functional total `ringWeightF`, `Proof/Whir/RingWeightW`); the first `RingWeight.spec` is false (argued: its `Pre` admits an unaligned `r`, whose doublewords `memcpy` does not copy) | env; clmul table |
| 133 | `verifier::ring_switch::ring_coefficients` | 116 | A | Table/WhirP8P3h `ringCoefficientsW` (windowed, `RingSwitch.CoefficientsPreAl` with `RingCoefficientsT.PreT`, from the functional total `ringCoefficientsF`, `Proof/Whir/RingCoefficientsW`, over `eMul`, `frobenius8`, `memcpy`; post `RingSwitch.CoefficientsPost` with `RingCoefficientsT.PostT`); the first `coefficientsSpec` (wrong registers) and P4's `coefficientsSpecR` (false for an unaligned nonempty `g`: `memcpy` copies bytes, the slice's words are read at unaligned addresses; argued, Spec/Whir/RingSwitchAl) stay unproved | env; clmul table |
| 134 | `verifier::ring_switch::ring_target` | 109 | A | Table/WhirP8P3h `ringTargetW` (windowed, `RingSwitch.TargetPreR` with `RingTargetT.PreT`, from the functional total `ringTargetF`, `Proof/Whir/RingTargetW`, over `ringPsiOwn`, `polyEvalOwn`, `frobenius8`, `eMul`; post `RingSwitch.TargetPost`); the first `targetSpec` (wrong registers) stays unproved | env; clmul table |
| 135 | `verifier::ring_switch::ring_psi` | 46 | A | Table/Whir `ringPsi`; over owned slices (`OwnSliceT.OwnSlice`): Table/MultilinearP8p4 `ringPsiOwn` (Proof/Whir/RingPsiOwn) | clmul table |
| 136 | `verifier::ring_switch::frobenius_8` | 13 | A | Table/Whir `frobenius8` | none |

### Verifier.Transcript (A 11/435, C 5/557)

| # | function | instr | class | where | remaining hypotheses |
| --- | --- | --- | --- | --- | --- |
| 43 | `<verifier::transcript::Transcript>::new` | 20 | A | Table/Transcript `new`; with Sponge::new proved: Table/TranscriptP8P2b `transcriptNew` | keccak tables (`hk`) (the old theorem: Sponge::new (213)) |
| 44 | `<verifier::transcript::Transcript>::next_scalars` | 97 | A | Table/TranscriptP8P2h `nextScalars` (`Proof/Transcript/NextScalarsP`, over `reserve`'s corrected `ReserveSpecA`) | keccak tables, env |
| 50 | `verifier::transcript::grinding_bits` | 88 | A | Table/Transcript `grindingBits` | none |
| 51 | `<verifier::transcript::Transcript>::grind_check` | 42 | A | Table/Transcript `grindCheck`; over MemsetSpecO: Table/TranscriptP8P1 `grindCheck`; with keccak_f proved: Table/TranscriptP8P2b `grindCheck` | keccak tables (`hk`) (the P8P1 theorem: keccak_f; the old theorem: memset (224, the false MemsetSpec); keccak_f; memcpy (223)) |
| 52 | `<verifier::transcript::Sponge>::sample` | 19 | A | Table/Transcript `sample`; over MemsetSpecO: Table/TranscriptP8P1 `sample`; with keccak_f proved: Table/TranscriptP8P2b `sample` | keccak tables (`hk`) (the P8P1 theorem: keccak_f; the old theorem: memset (224, the false MemsetSpec); keccak_f; memcpy (223)) |
| 67 | `<verifier::transcript::Transcript>::finish` | 13 | A | Table/Transcript `finish` | none |
| 78 | `<verifier::transcript::Transcript>::merkle` | 148 | A | Table/TranscriptP8P2f `merkleAlN` (Merkle.specAlN, Spec/Transcript/MerkleAlN; `Proof/Transcript/MerkleP`). Merkle.specR (Spec/Transcript/MerkleR) is false by `hash_leaf`'s unaligned-leaf argument (track P2d), and Merkle.specAl (Spec/Transcript/MerkleAl, track P2e) at block length `0` (argued, track P2f: the code tests only `x & (x - 1)`, the Model's `log2_strict` rejects `0`); specAlN adds `regs .x13 ≠ 0`. Obligation: the block length nonzero at both sites (`verify_whir` closure): at 351 it is `x8 = 1 << (s & 63)` (label 255, argued); at 710 `x13 = x8` (label 705), whose only reaching write is label 255, the same `1 << (s & 63)` (argued, review W8 P2f; `whir.rs:276` computes one block length per level for both calls, and `Model/Whir.lean:734` the same nonzero value) | keccak tables (`hd`), `log2_strict`'s tables (`hdat`), env (`hnext`, `hend`) |
| 85 | `verifier::transcript::sumcheck` | 116 | C | Spec/Transcript/Sumcheck (unmeetable at 3 static sites); use Sumcheck.specS (Spec/Transcript/SumcheckS) | - |
| 107 | `<verifier::transcript::Transcript>::sumcheck_round_poly` | 159 | C | Spec/Transcript/SumcheckRoundPoly (unmeetable from the static sites); use SumcheckRoundPoly.specS (Spec/Transcript/SumcheckS) | - |
| 109 | `<verifier::transcript::Transcript>::next_scalar` | 34 | A | Table/Transcript `nextScalar`; over MemsetSpecO: Table/TranscriptP8P1 `nextScalar`; with keccak_f proved: Table/TranscriptP8P2b `nextScalar` | keccak tables (`hk`) (the P8P1 theorem: keccak_f; the old theorem: memset (224, the false MemsetSpec); keccak_f; memcpy (223)) |
| 111 | `<verifier::transcript::Transcript>::next` | 19 | A | Table/Transcript `next` | none |
| 112 | `<verifier::transcript::Sponge>::absorb` | 43 | A | Table/Transcript `absorb`; over MemsetSpecO: Table/TranscriptP8P1 `absorb`; with keccak_f proved: Table/TranscriptP8P2b `absorb` | keccak tables (`hk`) (the P8P1 theorem: keccak_f; the old theorem: memset (224, the false MemsetSpec); keccak_f; memcpy (223)) |
| 113 | `<verifier::transcript::Sponge>::duplex` | 68 | A | Table/Transcript `duplex`; over MemsetSpecO: Table/TranscriptP8P1 `duplex`; with keccak_f proved: Table/TranscriptP8P2b `duplex` | keccak tables (`hk`) (the P8P1 theorem: keccak_f; the old theorem: memset (224, the false MemsetSpec); keccak_f; memcpy (223)) |
| 132 | `<verifier::transcript::Transcript>::samples` | 68 | A | Table/Transcript `samples`; over MemsetSpecO, with memcpy and reserve: Table/TranscriptP8P1 `samples`; with keccak_f proved: Table/TranscriptP8P2b `samples` | env; keccak tables (`hk`) (the P8P1 theorem: env; keccak_f) |
| 149 | `<verifier::transcript::Sponge>::absorb_nonce` | 21 | A | Table/Transcript `absorbNonce`; over MemsetSpecO: Table/TranscriptP8P1 `absorbNonce`; with keccak_f proved: Table/TranscriptP8P2b `absorbNonce` | keccak tables (`hk`) (the P8P1 theorem: keccak_f; the old theorem: memset (224, the false MemsetSpec); keccak_f; memcpy (223)) |
| 213 | `<verifier::transcript::Sponge>::new` | 37 | A | Table/TranscriptP8P2b `spongeNew` (`Proof/Transcript/SpongeNewP`, windows-free `SpongeNew.spec`) | keccak tables (`hk`) |

### Verifier.Whir (A 2/52, C 11/1977, D 1/79)

| # | function | instr | class | where | remaining hypotheses |
| --- | --- | --- | --- | --- | --- |
| 74 | `verifier::whir::verify_whir::<verifier::verify_stacked_opening::{cl...` | 928 | C | Spec/Whir/StackedOpening whirSpec (false: writes the root); whirSpecR (Spec/Whir/StackedOpeningR) is false too on an unaligned nonempty leaf (argued, track P2e: it calls `Transcript::merkle` at steps 351 and 710 with its transcript); use whirSpecAl (Spec/Whir/StackedOpeningAl: `WhirPreR` and `TranscriptAl`) | - |
| 75 | `verifier::whir::derive_config` | 150 | A | Table/WhirP8P3d `deriveConfigW` (windowed, `DeriveConfig.Post` with `DeriveConfigT.PreT` and `PostT`, from the functional total `deriveConfigF`, `Proof/Whir/DeriveConfigW`); the first `DeriveConfig.spec` stays unproved | env; data: WHIR query tables (InData) |
| 76 | `<verifier::whir::Subspace>::new` | 80 | A | Table/WhirP8P3f `subspaceNewW` (windowed, from `SubspaceNewT.PreT` alone, from the functional total `subspaceNewF`, `Proof/Whir/SubspaceNewW`; post `Subspace.NewPost` with `PostT`); the first `newSpec` stays unproved | env; clmul table |
| 77 | `verifier::whir::sample_queries` | 139 | A | Table/WhirP8P2g `sampleQueriesN` (sampleQueriesSpecN, Spec/Whir/SampleQueriesN; `Proof/Whir/SampleQueriesP`, windows-free). sampleQueriesSpec (Spec/Whir/Transcript) is false at block length `0` (argued, track P2g: the code tests only `x & (x - 1)`, the Model's `log2_strict` rejects `0`; with count `0` the slot gets `Vec { cap: 0, .. }`, not `Err`); specN adds `regs .x12 ≠ 0`. Obligation: the block length nonzero at both sites (`verify_whir` closure 324 and 693: `x12 = x8`, the level's block length, the value row 78 argues nonzero; traced per site, review W8 P2g: at steps 324 and 693 the only write reaching `x12` is the copy of `x8`, whose only reaching write is label 255, `1 << (x11 & 63)`) | keccak tables (`hd`), `log2_strict`'s tables (`hdat`), env (`hnext`, `hend`) |
| 79 | `<verifier::whir::Subspace>::at` | 96 | A | Table/WhirP8P3c `subspaceAtW` (windowed, `Subspace.AtPre` with `SubspaceAtT.PreT`, from the functional total `subspaceAtF`, `Proof/Whir/SubspaceAtW`; second functional contract with `SubspaceAtT.PostT` kept: Table/WhirP8P3g `subspaceAtFT`, used by `induced_weight`); the first `atSpec` stays unproved | env; clmul table |
| 80 | `verifier::whir::novel_eval` | 35 | A | Table/WhirP8P3e `novelEvalW` (windowed, `Subspace.EvalPre` with `NovelEvalT.PreT`, from the functional total `novelEvalF`, `Proof/Whir/NovelEvalW`); the first `evalSpec` stays unproved | env; clmul table |
| 82 | `verifier::whir::ext_row` | 57 | A | Table/WhirP8P3d `extRowW` (windowed, `ExtRow.Pre` with `ExtRowT.PreT`, post `ExtRow.Post` with `ExtRowT.PostT`, from the functional total `extRowF`, `Proof/Whir/ExtRowW`); the first `ExtRow.spec` stays unproved | env |
| 83 | `verifier::whir::fold_row` | 104 | A | Table/WhirP8P3b `foldRowW` (windowed, `FoldRow.specR`'s pre with `FoldRowT.PreT`, from the functional total `foldRowF`, `Proof/Whir/FoldRowW`); the first `FoldRow.spec` stays unproved | clmul table |
| 86 | `verifier::whir::verify_whir::<verifier::verify_stacked_opening::{cl...` | 79 | A | Table/WhirP8P3h `lanesOfW` (windowed, new spec Spec/Whir/LanesOf `Pre` with `LanesOfT.PreT`, from the functional total `lanesOfF`, `Proof/Whir/LanesOfW`, over `WhirP8P3d.extRowF`; post `LanesOf.Post` (`Model.lanesOfRust`) with `LanesOfT.PostT`) | env |
| 89 | `<verifier::whir::GluedWeight>::evaluate` | 31 | A | Table/WhirP8P3g `gluedWeightEvaluateW` (windowed, `GluedWeightEvaluate.Pre` with `GluedWeightEvaluateT.PreT`, from the functional total `gluedWeightEvaluateF`, `Proof/Whir/GluedWeightEvaluateW`, over `inducedWeightF`); Table/Whir `gluedWeightEvaluate` (windows-free) still takes `InducedWeight.spec` | env; clmul table |
| 97 | `verifier::whir::induced_weight` | 115 | A | Table/WhirP8P3g `inducedWeightW` (windowed, `InducedWeight.Pre` with `InducedWeightT.PreT`, from the functional total `inducedWeightF`, `Proof/Whir/InducedWeightW`; post `InducedWeight.Post`); the first `InducedWeight.spec` stays unproved | env; clmul table |
| 116 | `verifier::whir::novel_basis` | 108 | A | Table/WhirP8P3e `novelBasisW` (windowed, `Subspace.BasisPre` with `NovelBasisT.PreT`, from the functional total `novelBasisF`, `Proof/Whir/NovelBasisW`; its post adds that the Model's answer exists on a return and the capacity is at least 1); the first `basisSpec` stays unproved | env; clmul table |
| 126 | `verifier::whir::subspace_roots` | 165 | A | Table/WhirP8P3f `subspaceRootsW` (windowed, from `SubspaceRootsT.PreT` alone, from the functional total `subspaceRootsF`, `Proof/Whir/SubspaceRootsW`; its post adds that the Model's answer exists); the first `rootsSpec` stays unproved | env; clmul table |
| 128 | `verifier::whir::whir_queries` | 21 | A | Table/Whir `whirQueries` | data: WHIR query tables (InData) |

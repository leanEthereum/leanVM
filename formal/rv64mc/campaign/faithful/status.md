# The faithful image's ledger

One row per template `main` reaches, and `_start`: 137 rows, every function of `campaign/faithful/cg.json` (`python3 -I campaign/scripts/callgraph.py . campaign/faithful/cg.json GenF`, `reachable 136 of 143 instrs 44997`). Columns and the rules for editing are `WFcommon.md` section 10: a worker edits only its own rows; only the lead adds or removes rows; notes go after the table. Rows are sorted by track (`T`, `F`, `W`, `B`, `K`, `L`, `E`, then `P1` for the functions proved before phase P), wave, height. Batch I filled the track, wave and heap columns from `waves.md`'s track tables (sections 3.1 to 3.6 and 7.0), and the contract column with the planned names of `waves.md` 2.3 (marked planned until the owner freezes the `def`). `campaign/scripts/frontier_now.py campaign/faithful/status.md` lists the functions whose callees all have a frozen or proved contract.

| function | track | wave | instr | be | heap | contract | state | theorem | open | commit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `CompilerBuiltins.Mem.Memcpy` | T | 1 | 132 | 9 | none | `MemcpyGH` (`Shared/Contracts/Mem`) | closed | `Mem.Memcpy.builtins_image` | env | `1a5bf3ec0` |
| `CompilerBuiltins.Mem.Memmove` | T | 1 | 276 | 19 | none | `MemmoveGH` (`Shared/Contracts/Mem`) | closed | `Mem.Memmove.builtins_image` | env | `1a2bcb496` |
| `Memcmp` | T | 1 | 12 | 1 | none | `MemcmpH` (`Shared/Contracts/Mem`) | closed | `Mem.Memcmp.memcmp_image` | env | `e5e08df55` |
| `Memset` | T | 1 | 38 | 3 | none | `MemsetGH`, `MemsetH` (`Shared/Contracts/Mem`, `BytecodeNew/Defs`) | closed | `Mem.Memset.memset_image`, `memsetH_image` | env (`memsetH_image`: heap end 8-aligned) | `346e62c79` |
| `Core.Panicking.PanicNounwindFmt` | T | 1 | 2 | 0 | none | `AbortsH` (`CoreH/Contract`) | closed | `Runtime.Panics.panicNounwindFmt_image` | env | `346e62c79` |
| `Memcpy` | T | 1 | 2 | 0 | none | `MemcpyGH`, `MemcpyH` (`Shared/Contracts/Mem`, `BytecodeNew/Defs`) | closed | `Mem.Closure.memcpy_image`, `memcpyH_image` | env (`memcpyH_image`: heap end 8-aligned) | `30a4fc972` |
| `Memmove` | T | 1 | 2 | 0 | none | `MemmoveGH` (`Shared/Contracts/Mem`) | closed | `Mem.Closure.memmove_image` | env | `1a2bcb496` |
| `Alloc.Vec.VecAnyAny.Remove.AssertFailed` | T | 1 | 16 | 0 | none | `AbortsH` (`CoreH/Contract`) | closed | `Runtime.Panics.removeAssertFailed_image` | env | `346e62c79` |
| `Alloc.Vec.VecAnyAny.SplitOff.AssertFailed` | T | 1 | 16 | 0 | none | `AbortsH` (`CoreH/Contract`) | closed | `Runtime.Panics.splitOffAssertFailed_image` | env | `346e62c79` |
| `Core.Panicking.AssertFailedInner` | T | 1 | 2 | 0 | none | `AbortsH` (`CoreH/Contract`) | closed | `Runtime.Panics.assertFailedInner_image` | env | `346e62c79` |
| `Core.Panicking.Panic` | T | 1 | 2 | 0 | none | `AbortsH` (`CoreH/Contract`) | closed | `Runtime.Panics.panic_image` | env | `346e62c79` |
| `Core.Panicking.PanicBoundsCheck` | T | 1 | 2 | 0 | none | `AbortsH` (`CoreH/Contract`) | closed | `Runtime.Panics.panicBoundsCheck_image` | env | `346e62c79` |
| `Core.Panicking.PanicConst.PanicConstDivByZero` | T | 1 | 2 | 0 | none | `AbortsH` (`CoreH/Contract`) | closed | `Runtime.Panics.panicConstDivByZero_image` | env | `346e62c79` |
| `Core.Result.UnwrapFailed` | T | 1 | 2 | 0 | none | `AbortsH` (`CoreH/Contract`) | closed | `Runtime.Panics.unwrapFailed_image` | env | `346e62c79` |
| `Core.Slice.Index.SliceIndexFail` | T | 1 | 2 | 0 | none | `AbortsH` (`CoreH/Contract`) | closed | `Runtime.Panics.sliceIndexFail_image` | env | `346e62c79` |
| `Rustc.RdlAllocErrorHandler` | T | 1 | 15 | 0 | none | `AbortsH` (`CoreH/Contract`) | closed | `Runtime.Panics.rdlAllocErrorHandler_image` | env | `346e62c79` |
| `Verifier.Hash.KeccakF` | T | 1 | 390 | 2 | none | `KeccakFC` (`Shared/Contracts/Hash`) | closed | `Mem.Closure.keccakF_closed` | env (`KeccakFData`, stack limit 8-aligned) | `465b07d30` |
| `Core.Panicking.AssertFailedUsizeUsize` | T | 1 | 5 | 0 | none | `AbortsH` (`CoreH/Contract`) | closed | `Runtime.Panics.assertFailedUsizeUsize_image` | env | `346e62c79` |
| `Rustc.RustAllocErrorHandler` | T | 1 | 2 | 0 | none | `AbortsH` (`CoreH/Contract`) | closed | `Runtime.Panics.rustAllocErrorHandler_image` | env | `346e62c79` |
| `Alloc.Alloc.HandleAllocError` | T | 1 | 7 | 0 | none | `AbortsH` (`CoreH/Contract`) | closed | `Runtime.Panics.handleAllocError_image` | env | `346e62c79` |
| `Verifier.Hash.KeccakHash` | T | 2 | 665 | 1 | none | `KeccakH` (`Shared/Contracts/Hash`) | closed | `Hash.KeccakHash.keccakHash_image` | env (`KeccakFData`, stack limit 8-aligned; `1152 ≤ need`) | `3d01abeaea` |
| `Verifier.Transcript.Sponge.Duplex` | T | 2 | 70 | 0 | none | `DuplexC` (`Shared/Contracts/Transcript`) | closed | `Transcript.Duplex.duplex_image` | env (`KeccakFData`, stack limit 8-aligned; `880 ≤ need`) | `f0428e0257` |
| `Verifier.Transcript.Transcript.GrindCheck` | T | 2 | 88 | 0 | none | `GrindCheckC` (`Shared/Contracts/Transcript`) | closed | `Transcript.GrindCheck.grindCheck_image` | env (`KeccakFData`, stack limit 8-aligned; `928 ≤ need`) | `2aa008d5b4` |
| `Verifier.Transcript.Transcript.NextScalar` | T | 2 | 74 | 0 | none | `NextScalarC` (`Shared/Contracts/Transcript`) | closed | `Transcript.NextScalar.nextScalar_image` | env (`KeccakFData`, stack limit 8-aligned; `928 ≤ need`) | `2aa008d5b4` |
| `Verifier.Transcript.Transcript.Sample` | T | 2 | 19 | 0 | none | `SampleC` (`Shared/Contracts/Transcript`) | closed | `Transcript.Sample.sample_image` | env (`KeccakFData`, stack limit 8-aligned; `896 ≤ need`) | `f0428e0257` |
| `Verifier.RingSwitch.Frobenius8` | T | 3 | 123 | 1 | none | `Frobenius8C` (`Shared/Contracts/VecRuntime`) | fuzzed |  |  |  |
| `Alloc.Boxed.BoxNewUninit` | T | 3 | 24 | 0 | alloc | `BoxNewUninitC` (`Shared/Contracts/VecRuntime`) | fuzzed |  |  |  |
| `Alloc.Vec.VecE.AsClone.Clone` | T | 3 | 43 | 0 | alloc | `CloneEC` (`Shared/Contracts/VecRuntime`) | fuzzed |  |  |  |
| `Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal` | T | 3 | 67 | 1 | alloc | `FromElemEC` (`Shared/Contracts/VecRuntime`) | fuzzed |  |  |  |
| `Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal` | T | 3 | 86 | 3 | alloc | `FromElemOptEC` (`Shared/Contracts/Runtime`) | closed | `Runtime.FromElemOpt.total_image` | env (`isize::MAX / 24` word in `env.data`) | `e82ea37841` |
| `Core.Ptr.DropGlueRingWeight` | T | 3 | 34 | 0 | consume | `RingWeightDropC` (`Shared/Contracts/VecRuntime`) | fuzzed |  |  |  |
| `Verifier.Transcript.Transcript.Merkle` | T | 3 | 376 | 9 | alloc | `MerkleC` (`Shared/Contracts/Merkle`) | fuzzed |  |  |  |
| `Alloc.Slice.SliceRefSliceE.AsConcatE.Concat` | T | 3 | 97 | 4 | alloc | `ConcatSliceEC` (`Shared/Contracts/Runtime`) | closed | `Runtime.ConcatSlice.total_image` | env (`hae`; `320 ≤ need`) | `be0b1d6683` |
| `Alloc.Slice.SliceVecE.AsConcatE.Concat` | T | 3 | 112 | 3 | alloc | `ConcatVecEC` (`Shared/Contracts/Runtime`) | closed | `Runtime.ConcatVec.total_image` | env (`hae`; `320 ≤ need`) | `be0b1d6683` |
| `Verifier.Transcript.Transcript.NextScalars` | T | 3 | 195 | 5 | alloc | `NextScalarsC` (`Shared/Contracts/Transcript`) | closed | `Transcript.NextScalars.total_image` | env (`hae`, `KeccakFData`, stack limit 8-aligned; `1040 ≤ need`) | `89a08217f3` (parts in `61061e147b`) |
| `Verifier.Transcript.Sumcheck` | T | 4 | 542 | 6 | alloc | `SumcheckC` (planned, `waves.md` 2.3) | todo |  |  |  |
| `Verifier.RingSwitch.RingSwitch` | T | 5 | 2481 | 8 | alloc | `RingSwitchC` (`Shared/Contracts/RingSwitch`) | fuzzed |  |  |  |
| `Verifier.Field.Clmul` | F | 1 | 273 | 0 | none | `ClmulC` (`Shared/Contracts/Field`) | closed | `Field.Clmul.total_image` | env (class mask in `env.data`) | `b9be43ce5` |
| `Verifier.Field.E.AsMul.Mul` | F | 1 | 75 | 0 | none | `EMulC` (`Shared/Contracts/Field`) | closed | `Field.EMul.total_image` | env | `b9be43ce5` |
| `Verifier.Field.E.Pow` | F | 1 | 227 | 2 | none | `EPowC` (`Shared/Contracts/Field`) | closed | `Field.EPow.total_image` | env (two `env.data` words) | `b9be43ce5` |
| `Verifier.Multilinear.IndexMle` | F | 1 | 204 | 1 | none | `IndexMleC` (`Shared/Contracts/Multilinear`) | closed | `Multilinear.IndexMle.total_image` | env | `b9be43ce5` |
| `Verifier.Multilinear.PolyEval` | F | 1 | 101 | 1 | none | `PolyEvalC` (`Shared/Contracts/Multilinear`) | closed | `Multilinear.PolyEval.total_image` | env | `b9be43ce5` |
| `Verifier.Multilinear.Dot` | F | 1 | 114 | 1 | none | `DotC` (`Shared/Contracts/Multilinear`), Fail `dotRust = none` | closed | `Multilinear.Dot.total_image` | env | `5c46d990e` |
| `Verifier.Multilinear.EqEval` | F | 1 | 110 | 1 | none | `EqEvalC` (`Shared/Contracts/Multilinear`), Fail `eqEvalRust = none` | closed | `Multilinear.EqEval.total_image` | env | `5c46d990e` |
| `Verifier.Multilinear.MultilinearEvalK` | F | 2 | 492 | 0 | none | `MultilinearEvalKC` (`Multilinear/MultilinearEvalK/Defs`) | closed | `Multilinear.MultilinearEvalK.total_image` | env | `41e3b5c64` |
| `Verifier.Field.K.Inv` | F | 2 | 948 | 3 | none | `KInvC` (`Shared/Contracts/Field`) | closed | `Field.KInv.total_image` | env | `dab9922a5` |
| `Verifier.Multilinear.Scaler.New` | F | 2 | 293 | 3 | alloc | `ScalerNewC` (`Multilinear/ScalerNew/Defs`) | closed | `Multilinear.ScalerNew.total_image` | env | `5c46d990e` |
| `Verifier.Field.Scaled.Mul` | F | 2 | 290 | 0 | none | `ScaledMulC` (`Field/ScaledMul/Defs`) | closed | `Field.ScaledMul.total_image` | env | `41e3b5c64` |
| `Verifier.Field.E.SumChainIntoIterEIntoIterE` | F | 2 | 77 | 2 | consume | `ESumChainC` (`Shared/Contracts/Field`) | closed | `Field.ESumChain.total_image` | env | `9c9a48105` |
| `Verifier.Multilinear.StackOffsets` | F | 3 | 137 | 6 | alloc | `StackOffsetsC` (`Shared/Contracts/Multilinear`; Pre fixed at `3c23e7f477`) | closed | `Multilinear.StackOffsets.total_image` | env (`hae`: the image's allocator) | `a07bd394df` |
| `Core.Ptr.DropGlueVecTStackWeightEE` | F | 3 | 102 | 7 | consume | `StackClaimsDropC` (`Drop/DropGlueVecStackClaimsDefs`; `StackWeightAtH` over T's `RingWeightAtH`, pending in `Shared/Repr/PendingRingWeight`) | closed | `Drop.StackClaims.contract_image` | env | `0caede991e` |
| `Verifier.Multilinear.Placement.EqAbove` | F | 3 | 102 | 1 | scoped | `EqAboveC` (`Shared/Contracts/Multilinear`; Pre excludes `variables > len`, owed below) | closed | `Multilinear.EqAbove.total_image` | env (`hae`: the image's allocator; `hd`: `eq_eval`'s clmul mask in the data) | `d837343e46` |
| `Verifier.Field.Powers` | F | 3 | 154 | 2 | alloc | `PowersC` (`Shared/Contracts/Field`) | closed | `Field.Powers.total_image` | env (`hae`: the image's allocator; `hd`: `clmul`'s class mask in `env.data`) | `9c35ba1f04` |
| `Verifier.Multilinear.Placement.StackPoint` | F | 3 | 95 | 1 | alloc | `StackPointC` (`Shared/Contracts/StackPoint`; Pre excludes `variables > stack_log`) | image | `Multilinear.StackPoint.total_image` | `ConcatSliceEC` (`concat`, every `need ≥ 320`), env (`hae`: the image's allocator) | `52462bccc6` |
| `Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45` | F | 3 | 100 | 3 | alloc | `ExtendClaimsC` (`Shared/Contracts/ExtendClaims`, frozen in round 4; exact stop, Fail a column past the placements; over L's `LayoutAtH`, `capTo`) | image | `Multilinear.ExtendClaims.total_image` | `ConcatSliceEC` (`concat`, through `stack_point`, every `need ≥ 320`), env (`hae`: the image's allocator; `592 ≤ need`) | `0a6ec129c4` |
| `Verifier.Multilinear.EqKernel` | F | 4 | 1012 | 5 | alloc | `EqKernelC` (`Shared/Contracts/Multilinear`; Pre excludes `len ≥ 64`) | fuzzed |  |  |  |
| `Verifier.Multilinear.MultilinearEvalE` | F | 4 | 1009 | 5 | scoped | `MultilinearEvalEC` (`Shared/Contracts/Multilinear`; Pre fixed in review round 1, C1) | fuzzed |  |  |  |
| `Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.Closure0` | W | 1 | 92 | 2 | alloc | `LanesOfC` (`Whir/Contracts`) | closed | `Whir.LanesOf.total_image` | env | `87b66a307` |
| `Verifier.Whir.FoldRow` | W | 1 | 970 | 3 | consume | `FoldRowC` (`Whir/Contracts`) | closed | `Whir.FoldRow.total_image` | env | `40447ae374` |
| `Verifier.Whir.DeriveConfig` | W | 1 | 205 | 6 | alloc | `DeriveConfigC` (`Whir/Contracts`) | image | `Whir.DeriveConfig.total_image` | `MemcpyGH` | `ea68c79cf` |
| `Verifier.Whir.SampleQueries` | W | 1 | 164 | 5 | alloc | `SampleQueriesC` (`Whir/Contracts`) | image | `Whir.SampleQueries.total_image` | `DuplexC` | `16504b3a1` |
| `Verifier.Whir.Subspace.At` | W | 1 | 209 | 2 | alloc | `SubspaceAtC` (`Whir/Contracts`) | image | `Whir.SubspaceAt.total_image` | `ClmulC` | `6defb41f9` |
| `Verifier.Whir.SubspaceRoots` | W | 1 | 541 | 4 | alloc | `SubspaceRootsC` (`Whir/Contracts`) | image | `Whir.SubspaceRoots.total_image` | `MemmoveGH`, `MemcpyGH` | `03d64d3323` |
| `Verifier.RingSwitch.RingWeight.Evaluate` | W | 2 | 1057 | 3 | scoped |  | todo |  |  |  |
| `Verifier.ReadOod` | W | 2 | 154 | 5 | alloc |  | todo |  |  |  |
| `Verifier.Whir.NovelEval` | W | 2 | 520 | 5 | scoped |  | todo |  |  |  |
| `Verifier.VerifyStackedOpening.Closure1` | W | 3 | 196 | 4 | scoped |  | todo |  |  |  |
| `Verifier.Whir.GluedWeight.Evaluate` | W | 3 | 1496 | 5 | scoped |  | todo |  |  |  |
| `Verifier.VerifyStackedOpening` | W | 4 | 2127 | 29 | alloc |  | todo |  |  |  |
| `Alloc.Vec.VecColumnClaim.AsFromArrColumnClaimN2.From` | B | 1 | 41 | 0 | alloc | `ClaimsFromC` (`Bus/ClaimsFrom/Defs`) | closed | `Bus.ClaimsFrom.total_image` | env | `aa82e33601` |
| `Verifier.Bus.VerifyBusBalance.Closure0` | B | 1 | 61 | 0 | alloc | `ClaimC` (`Bus/Claim/Defs`) | closed | `Bus.Claim.total_image` | env | `aa82e33601` |
| `Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapHe708b3b5.FromIter` | B | 1 | 67 | 1 | alloc | `ShiftedC` (`Bus/Shifted/Defs`) | closed | `Bus.Shifted.total_image` | env | `86dc49f2d` |
| `Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3` | B | 1 | 121 | 0 | alloc | `TryMapC` (`Bus/TryMap/Defs`); Fail `TryMapFail`: a column at or past `memory`'s length | closed | `Bus.TryMap.total_image` | env | `d4447b6f93` |
| `Verifier.Layout.Form.Evaluate` | B | 1 | 834 | 3 | none | `FormEvalC` (`Layout/FormEval/Defs`); Fail `FormFail`: a monomial's index at or past the column's length | closed | `Layout.FormEval.total_image` | env (the class mask in `env.data`) | `913d80bf79` |
| `Verifier.Layout.Table.Constraints` | B | 1 | 186 | 0 | alloc | `ConstraintsC` (`Layout/TableConstraints/Defs`); Fail `ConstraintsFail`: `JUMP` with at most 13 columns | closed | `Layout.TableConstraints.total_image` | env (the class mask in `env.data`) | `6d0c877744` |
| `Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal` | B | 2 | 200 | 4 | alloc |  | todo |  |  |  |
| `Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal` | B | 2 | 276 | 12 | alloc |  | todo |  |  |  |
| `Core.Ptr.DropGlueBusLayout` | B | 2 | 34 | 0 | consume |  | todo |  |  |  |
| `Core.Ptr.DropGlueEnumerateIntoIteHf1b15719` | B | 2 | 44 | 2 | consume |  | todo |  |  |  |
| `Core.Ptr.DropGlueVecColumnClaim` | B | 2 | 57 | 2 | consume |  | todo |  |  |  |
| `Verifier.Bus.BusLayout` | B | 2 | 186 | 6 | alloc |  | todo |  |  |  |
| `Verifier.Bus.VerifyBusBalance.Closure2` | B | 2 | 167 | 0 | alloc |  | todo |  |  |  |
| `Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH0a73a2e7.FromIter` | B | 2 | 69 | 1 | alloc |  | todo |  |  |  |
| `Verifier.Bytecode.Bytecode.Evaluate` | B | 3 | 724 | 7 | scoped |  | todo |  |  |  |
| `Verifier.Bus.TableSumcheck` | B | 3 | 1573 | 24 | alloc |  | todo |  |  |  |
| `Verifier.Bus.VerifyBusBalance` | B | 4 | 3601 | 38 | alloc |  | todo |  |  |  |
| `Verifier.Keccak.KeccakShape.Segments` | K | 1 | 32 | 0 | none | `SegmentsC` (`Keccak/Segments`) | closed | `Keccak.Segments.total_image` | env | `c0b9373fb` |
| `Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter` | K | 1 | 181 | 2 | alloc | `NextWeightsC` (`Keccak/NextWeights/Defs`) | closed | `Keccak.NextWeights.total_image` | env (`hae`, `ClassMaskData`) | `3b006afc0` |
| `Core.Array.TryFromFnNeverShortCircuHc949fc7d` | K | 1 | 228 | 1 | none | `LaneWeightsC` (`Keccak/LaneWeights/Defs`) | closed | `Keccak.LaneWeights.total_image` | env (`ClassMaskData`, `DivFiveData`) | `9af90d3be` |
| `Core.Iter.Adapters.Zip.ZipChunksEIterE.AsZipImplChunksEIterE.New` | K | 1 | 28 | 0 | none | `ZipNewC` (`Keccak/ZipNew`) | closed | `Keccak.ZipNew.total_image` | env | `c0b9373fb` |
| `Core.Ptr.DropGlueClaim` | K | 1 | 45 | 0 | consume | `ClaimDropC`, `ClaimDropT` (`Drop/DropGlueClaimDefs`) | closed | `Drop.Claim.contract_image` | env | `7cbcc1414` |
| `Core.Ptr.DropGlueVecTVecEVecEE` | K | 1 | 68 | 2 | consume | `VecPairsDropC`, `VecPairsDropT` (`Drop/DropGlueVecPairsDefs`) | closed | `Drop.VecPairs.contract_image` | env | `7cbcc1414` |
| `Verifier.Keccak.LinearTransposeE` | K | 1 | 203 | 5 | alloc | `LinearTransposeC` (`Keccak/LinearTranspose/Defs`; `Fail`: `Model.linearTransposeRust ws = none`) | closed | `Keccak.LinearTranspose.total_image` | env (`hae`, `LtData`) | `68a62e5a4` |
| `Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3` | K | 1 | 136 | 2 | none | `SumLocalC` (`Keccak/SumLocal/Defs`; `Fail`: `Model.atLocalRust ws zs ls = none`) | closed | `Keccak.SumLocal.total_image` | env (`ClassMaskData`) | `4b2370c29` |
| `Verifier.Keccak.Open` | K | 2 | 1900 | 5 | alloc | `OpenC` (`Keccak/Open/Defs`; `Fail`: `openFail`) | image | `Keccak.Open.total_image` | `TrKeepT` (T's announced lemma), `SumcheckC`, `EqKernelC`, env (`ClassMaskData`) || `f0825084c` |
| `Verifier.Keccak.VerifyLayer` | K | 2 | 1850 | 14 | alloc | `VerifyLayerC` (`Keccak/VerifyLayer/Defs`; `Fail`: `vlFail`) | image | `Keccak.VerifyLayer.total_image` | `TrKeepT`, `TrSpongeT` (T's announced lemmas), `NextScalarsC`, `GrindCheckC`, `SumcheckC`, `EqKernelC`, env (`VlData`, `ClassMaskData`, `LtData`, `KeccakFData`, `stackLimit % 8 = 0`) || `ed4930990` |
| `Verifier.Keccak.VerifyKeccak` | K | 3 | 1245 | 17 | alloc |  | todo |  |  |  |
| `Verifier.Layout.Col` | L | 1 | 68 | 0 | alloc | `ColC` (`Layout/Defs`) | closed | `Layout.Col.total_image` | env (two `env.data` words, `0xa0000348`, `0xa00003e0`) | `7507ec49c1` |
| `Verifier.Layout.Prod` | L | 1 | 78 | 0 | alloc | `ProdC` (`Layout/Defs`) | closed | `Layout.Prod.total_image` | env (two `env.data` words, `0xa0000348`, `0xa00003e0`) | `7507ec49c1` |
| `Core.Ptr.DropGlueVecBusBlock` | L | 1 | 122 | 6 | consume | `DropBBSpecT` (`Drop/DropGlueVecBusBlockDefs`) | closed | `Drop.VecVecForm.bb_total_image` | env | `20c9bfbfc` |
| `Core.Ptr.DropGlueLayout` | L | 1 | 96 | 2 | consume | `DropLayoutSpecT` (`Drop/DropGlueLayoutDefs`) | closed | `Drop.VecVecForm.layout_total_image` | env | `20c9bfbfc` |
| `Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend` | L | 1 | 146 | 6 | alloc | `SpecExtendFormC` (`Layout/Defs`, corrected at `98fdbe2e7`) | closed | `Layout.SpecExtend.total_image` | env | `2697dae56d` |
| `Verifier.Layout.Form.AddScaled` | L | 1 | 325 | 12 | alloc | `AddScaledC` (`Shared/Contracts/Layout`) | closed | `Layout.AddScaled.total_image` | env (`hae`, class mask at `0xa0000348`) | `1213b88ae2` |
| `Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat` | L | 1 | 87 | 0 | alloc | `ConcatFormC` (`Layout/Defs`) | closed | `Layout.Concat.total_image` | env (`d_c8` at `0xa0000388`) | `3d3808eebb` |
| `Verifier.Layout.Flushes.StateDerived` | L | 2 | 168 | 2 | alloc |  | todo |  |  |  |
| `Verifier.Layout.FlushesKeccak.Closure3` | L | 2 | 322 | 8 | alloc |  | todo |  |  |  |
| `Verifier.Layout.Flushes.Counted` | L | 2 | 183 | 6 | alloc |  | todo |  |  |  |
| `Verifier.Layout.Flushes.Bytecode` | L | 2 | 392 | 12 | alloc |  | todo |  |  |  |
| `Verifier.Layout.Flushes.Memory` | L | 2 | 129 | 2 | alloc |  | todo |  |  |  |
| `Verifier.Layout.Flushes.MemoryCols` | L | 2 | 173 | 4 | alloc |  | todo |  |  |  |
| `Verifier.Layout.FlushesArith` | L | 3 | 883 | 18 | alloc |  | todo |  |  |  |
| `Verifier.Layout.BuildLayout` | L | 3 | 1448 | 54 | alloc | `BuildLayoutC` (`Shared/Contracts/Layout`; post `buildLayoutRust … = some l ∧ LayoutAtH M' a l bc bs`, or `none` and `Err`'s tag; `Pre` six rows; no `Fail`, stop `HeapStop`) | frozen |  |  |  |
| `Verifier.Layout.Tables` | L | 4 | 2823 | 37 | alloc |  | todo |  |  |  |
| `Core.Iter.Adapters.Zip.ZipIntoIterUsizeN2IntoIterTU64U64EN2.AsZipImplIntoIterUsizeN2Hde75014b.Next` | E | 1 | 27 | 0 | none |  | todo |  |  |  |
| `Core.Slice.Iter.IterTable.AsIterator.FoldUsizeMapFoldRefTableH135d2bfa` | E | 1 | 32 | 1 | none |  | todo |  |  |  |
| `Verifier.Walk` | E | 1 | 1345 | 18 | alloc |  | todo |  |  |  |
| `Main` | E | 2 | 581 | 17 | alloc |  | todo |  |  |  |
| `Start` | E | 3 | 10 | 0 | none |  | todo |  |  |  |
| `LinkedListAllocator.Hole.HoleList.AllocateFirstFit` | P1 |  | 79 | 4 | alloc | `AffSpecT` (`Alloc/AllocateFirstFitDefs`) | closed | `Alloc.AllocateFirstFit.total_image` | env | `2ad9aea62` |
| `VerifierRv64.Halt` | P1 |  | 4 | 1 | none | `HaltH` (`CoreH/Contract`) | closed | `Alloc.Halt.halt_image` | env | `69dc5b280` |
| `Core.Panicking.PanicFmt` | P1 |  | 2 | 0 | none | `AbortsH` | closed | `Alloc.Halt.panic_fmt_image` | env | `69dc5b280` |
| `Rustc.RustAlloc` | P1 |  | 24 | 0 | alloc | `RustAllocSpecT` (`Alloc/Hyps`) | closed | `Alloc.RustAlloc.total_image` | env | `e692b0c9d` |
| `Alloc.RawVec.CapacityOverflow` | P1 |  | 7 | 0 | none | `AbortsH` | closed | `Alloc.Halt.capacity_overflow_image` | env | `69dc5b280` |
| `LinkedListAllocator.Hole.HoleList.Deallocate` | P1 |  | 166 | 6 | consume | `DeallocSpecTC` (`Alloc/DeallocateDefs`) | closed | `Alloc.Deallocate.total_image` | env | `57c61bcde` |
| `Alloc.RawVec.RawVecInner.FinishGrow` | P1 |  | 97 | 0 | alloc | `FinishGrowSpecT` (`Alloc/Hyps`) | image | `Alloc.alloc_image_m` | `MemcpyH` | `e692b0c9d` |
| `Core.Ptr.DropGlueVecVecForm` | P1 |  | 122 | 6 | consume | `DropSpecT` (`Drop/DropGlueVecVecFormDefs`) | closed | `Drop.VecVecForm.total_image` | env | `e692b0c9d` |
| `Alloc.RawVec.HandleError` | P1 |  | 5 | 0 | none | `HandleErrH` (`Alloc/HandleError`) | closed | `Alloc.HandleError.total_image` | env | `e692b0c9d` |
| `Alloc.RawVec.RawVecColumnClaim.GrowOne` | P1 |  | 31 | 0 | alloc | `GrowOneSpecT` (`Alloc/Hyps`) | image | `Alloc.alloc_image_m` | `MemcpyH` | `e692b0c9d` |
| `Alloc.RawVec.RawVecE.GrowOne` | P1 |  | 31 | 0 | alloc | `GrowOneSpecT` (`Alloc/Hyps`) | image | `Alloc.alloc_image_m` | `MemcpyH` | `e692b0c9d` |
| `Alloc.RawVec.RawVecFoldRound.GrowOne` | P1 |  | 31 | 0 | alloc | `GrowOneSpecT` (`Alloc/Hyps`) | image | `Alloc.alloc_image_m` | `MemcpyH` | `e692b0c9d` |
| `Alloc.RawVec.RawVecGluedClaim.GrowOne` | P1 |  | 31 | 0 | alloc | `GrowOneSpecT` (`Alloc/Hyps`) | image | `Alloc.alloc_image_m` | `MemcpyH` | `e692b0c9d` |
| `Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal` | P1 |  | 38 | 0 | alloc | `DoReserveSpecT` (`Alloc/Hyps`) | image | `Alloc.alloc_image_m` | `MemcpyH` | `e692b0c9d` |
| `Alloc.RawVec.RawVecK.GrowOne` | P1 |  | 31 | 0 | alloc | `GrowOneSpecT` (`Alloc/Hyps`) | image | `Alloc.alloc_image_m` | `MemcpyH` | `e692b0c9d` |
| `Alloc.RawVec.RawVecTVecUsizeEE.GrowOne` | P1 |  | 31 | 0 | alloc | `GrowOneSpecT` (`Alloc/Hyps`) | image | `Alloc.alloc_image_m` | `MemcpyH` | `e692b0c9d` |
| `Alloc.RawVec.RawVecU16.GrowOne` | P1 |  | 31 | 0 | alloc | `GrowOneSpecT` (`Alloc/Hyps`) | image | `Alloc.alloc_image_m` | `MemcpyH` | `e692b0c9d` |
| `Alloc.RawVec.RawVecVecForm.GrowOne` | P1 |  | 31 | 0 | alloc | `GrowOneSpecT` (`Alloc/Hyps`) | image | `Alloc.alloc_image_m` | `MemcpyH` | `e692b0c9d` |
| `Verifier.Bytecode.Bytecode.New` | P1 |  | 951 | 25 | alloc | `NewContract`, `NewContractT` (`BytecodeNew/Cut`) | closed | `Hash.Closed.newContractT_image_c`, `newContract_image_c`, `newContractTH_image_c` (`_le`: every stack from `needNew 0 16 1152`) | env: `hae` (the image's allocator), `htag0`, `htag1` (`TAG`'s two words), `KeccakFData`, `hsl` (stack limit 8-aligned) | `3d01abeaea` |

## Notes

- `P1` rows: `open` lists the frozen callee contracts the image theorem still takes besides environment facts (`hae : env.alloc = AllocEnv.image`, `Bytecode::new`'s `htag0`, `htag1`). The allocator's `grow_one`, `do_reserve` and `finish_grow` are closed by `Alloc.alloc_image_m` up to `MemcpyH` (T1); `Bytecode::new` by `BytecodeNew.newContractT_image` up to `MemcpyGH`, `MemsetH` (T1) and `KeccakH` (T2).
- `heap` is the plan's; batch I's capture census (`contract-fuzz/run_capture_census_*.log`) compares it with every dynamic call on the fixtures, and `wi-defence.md` lists the disagreements. A row's owner corrects it when the contract is frozen.
- Batch I's census (`contract-fuzz/run_capture_census_701.log`, 72 runs over the 12 fixtures) changed one row: `Transcript::merkle` is `alloc`, not `scoped` as `waves.md` 3.1 has it: it returns `Result<Vec<&[K]>, VerifierError>`, and its `Vec` buffer is live on return at all 37 calls. Observed narrower than declared (allowed, the owner decides): `main` and `verify_stacked_opening` scoped, `drop<Enumerate<IntoIter<.., 3>>>` none on the fixtures. Never reached on the fixtures: `drop<RingWeight>` and the 13 panic stubs.
- The existing `MemsetH` (`BytecodeNew/Defs.lean`, destination in the heap) fails its `Pre` at the 1,410,877 `memset` calls of the fixtures whose destination is the caller's stack (12 sites, `keccak_f` among them); it holds at the 1,968 heap calls, `Bytecode::new`'s among them. The planned `MemsetGH` held at every call (`run_capture_memcpy_memset_703.log`).
- Environment facts of wave T1's image theorems (for E3; each discharged at the image by a kernel check): `htop : env.alloc.top % 8 = 0` (`Mem.Memset.memsetH_image`, `Mem.Closure.memcpyH_image`, `Mem.Closure.alloc_image_c`; `AllocEnv.image`'s heap end `0x78000000`); `hsl : env.stackLimit.toNat % 8 = 0` (`Hash.KeccakF.keccakF_image`, `Mem.Closure.keccakF_closed`; the image's `0xb0000000`); `KeccakFData env` (`keccak_f`'s round constants, `π` and `ρ` tables in `env.data` at the image's link addresses, `Shared/Contracts/Hash.lean`; non-vacuous: `Hash.envT_t1`); `Mem.Closure.newContractT_image_k` also takes `Bytecode::new`'s `hae`, `htag0`, `htag1`. The other T1 rows' image theorems take none.
- W1 rows (wave W1, `ww1-defence.md`): `open` names hypotheses besides environment facts (`hae`, static-data words in `env.data`, including `derive_config`'s table and slices). `ClmulC`, `MemmoveGH`, `MemcpyGH` are the `Shared/Contracts` statements, proved at the image by `Field.Clmul.total_image`, `Mem.memmove_image`, `Mem.memcpy_image` (closure at merge); `DuplexC` is T2's (`Shared/Contracts/Transcript.lean`; W's identical copy deleted at the merge of `dddf962725`), proved at the image by `Transcript.duplex_image`. `FoldRowC`'s `Fail` is the Model's failure (`foldRowRust … = none`); every other W1 contract is `ContractTH` (stop only without `Room`). `SampleQueriesC`'s `QueriesPre` gained `DstOk` for the sponge (approved, `2396e9772`). After the W1 review (`review-ww1.md`): `WhirConfigAtH` states the `queries` slice's words as `env.data` entries (S1: alignment and window by `WindowsH.data_ok`); `LanesPre` and `FoldPre` put the row's and the rounds' pointer conditions under `row = [] ∨`, `rs = [] ∨` (S2); `SubspaceRoots.total_image` holds at `GenF.Needs` (P1). **For `verify_whir` (W4):** `SampleQueriesC`'s post restates only the sponge; `Whir.sampleQueries_frame` (`Whir/SampleQueriesFrame.lean`) is the Model half (the next state differs only in the sponge), `TranscriptAtH.of_sponge` the memory half.
- Wave B1 (`wb1-defence.md`): `ClaimC`, `ClaimsFromC` and `ShiftedC` at the image; wave B1b (`wb1b-defence.md`): all six closed (only environment facts: `hae`, and the class mask's word in `env.data` for `Table::constraints` and `Form::evaluate`), `Shifted.run` split below 1M; `FormEvalPre`'s blocks 8-aligned (approved statement change, for track L's `FormAtH`). Pending reconciliation: `Layout/Pending.lean` (track F's `ClmulC`), `Layout/FieldPending.lean` (track F's field helpers), `FormEval/Defs.lean`'s `FormAtH` (track L's).
- Track F, wave F3: Rust-only panics excluded in a `Pre` and owed by the callers (review of F3's statements, minor 1). `EqAboveC`'s `variables ≤ point.len()`: owed by B4 (the pull and count layouts, `review-wb2-statements.md` R1-5) and W (`StackWeight::evaluate`, the `QKECCAK` placement against the opening's point), each as a Model lemma on decodable input. `EqKernelC`'s `len < 64`: immediate at every site (`Bytecode::evaluate`'s `require`, constant lengths in `keccak.rs`, `bus.rs`). `StackPointC`'s `variables ≤ stack_log`: excluded again in `ExtendClaimsPre` (every placement a claim names fits `stack_log`), owed by `walk`'s caller as a Model lemma on decodable input (every committed placement fits the stack), for track E. `ExtendClaimsC` (draft) states `extend_desugared`'s `panic_bounds_check` as its `Fail` (a claim's column at or past `placements.len()`, where the Model's `getD` skips the claim), with `¬ Fail` in the post; owed for track E: the Model lemma that it is unreachable on decodable input (every column claim's column is below `layout.placements.length`).
- Track F, wave F3, `extend_desugared`'s budget (`waves.md` section 6, 2,000,000 bytes): proved, `Multilinear.ExtendClaimsBudget.extendP_le` (`Multilinear/ExtendClaimsBudget.lean`), `extendP l claims cap len ≤ extendAllow` for any capacity, at most 160 claims, `len ≤ 1`, `l.stackLog ≤ 30` and every claim on a placement with a point at most `stack_log` long; owed for track E: those four shape facts at `walk`'s call (the last from decodable input, as the legacy `ClaimOk` had it).
- Track F, minor 7 of the review of F3's statements (deferred): `StackOffsetsPost` reads the tuple `(Vec<u64>, usize)`'s `usize` at `Vec.byteSize`, an offset `GenF.Layouts` has no entry for; it is checked on this image by capture and the unit states only, so recheck it on any regenerated image.
- `BuildLayoutC`'s post names the built layout (`buildLayoutRust … = some l`), so walk discharges K3's `depth = 12` (the word at `sp + 0x5a8`, `layout.keccak.depth`) by `LayoutAtH.keccak` and `buildLayoutRust_depth` (`Shared/Lemmas/LayoutBuild`, `883b711439`); `LayoutAtH` itself pins the word to `l.keccak.depth` only.
- Wave L1 (track L): `ColC`, `ProdC`, `SpecExtendFormC`, `ConcatFormC` are track-internal (`Layout/Defs.lean`), `AddScaledC` the frozen shared one; none has a `Fail` (the Model functions never fail; every stop is `HeapStop`). `SpecExtendFormC` was corrected after its freeze (`f226a6f9e`: the old elements' blocks in use) and again in L1b (`98fdbe2e7`); `Flushes::bytecode` calls it twice. `Col` and `Prod` close track F's `EPowC` with `Field.EPow.total_image` (its two `env.data` words). Wave L1b closed `add_scaled`, `spec_extend` and `concat` at the image (`wl1b-defence.md`).
- `RingSwitchC`'s peak `ringSwitchP n` charges the powers' `alignSize 128` and the images' `allocP (16 n)` together, but the code frees the powers before it allocates the images, so it over-charges by up to 128 bytes; `walk`'s budget may count on the smaller peak only through a refined contract (round 2 of `review-wt4-ringswitch.md`).

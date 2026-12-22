module

public import NativeRustcVmX64.Placed.Nodup
public import Bridge.VmAsm.Statement.FunctionsX64
public meta import Bridge.VmAsm.Statement.FunctionsX64

/-!
# Every function of `leanvm_verify`'s program placed

For each of the program's 126 functions `F`, `placed_F`: from `AllPlaced` (every function of
`VmAsm.Statement.X64.vmFunctions` placed somewhere in the host's program), `Vm.F.code` is `Placed`
at the index `AllPlaced` gives it. `allPlaced_of_prog`: a host whose program is `Vm.code` places
them all (`placed_of_nodup`, from distinct labels).
-/

namespace NativeRustcVmX64.Placement

open NativeRustcX64 VmAsm.Statement.X64

set_option maxRecDepth 8000

public section

section
variable [Host] (hP : AllPlaced)
include hP

theorem placed_SumcheckOfSumcheckPlain : Placed Vm.SumcheckOfSumcheckPlain.code (Classical.choose (hP 1 (by native_decide))) :=
  Classical.choose_spec (hP 1 (by native_decide))
theorem placed_SumcheckOfVerifyLayer : Placed Vm.SumcheckOfVerifyLayer.code (Classical.choose (hP 2 (by native_decide))) :=
  Classical.choose_spec (hP 2 (by native_decide))
theorem placed_SumcheckOfGkrStep : Placed Vm.SumcheckOfGkrStep.code (Classical.choose (hP 3 (by native_decide))) :=
  Classical.choose_spec (hP 3 (by native_decide))
theorem placed_EachRowOfNextLevel : Placed Vm.EachRowOfNextLevel.code (Classical.choose (hP 4 (by native_decide))) :=
  Classical.choose_spec (hP 4 (by native_decide))
theorem placed_EachRowOfFinalLevel : Placed Vm.EachRowOfFinalLevel.code (Classical.choose (hP 5 (by native_decide))) :=
  Classical.choose_spec (hP 5 (by native_decide))
theorem placed_EqEvalFnOfProgramEvaluate : Placed Vm.EqEvalFnOfProgramEvaluate.code (Classical.choose (hP 6 (by native_decide))) :=
  Classical.choose_spec (hP 6 (by native_decide))
theorem placed_MultilinearEvalByOfMultilinearEval : Placed Vm.MultilinearEvalByOfMultilinearEval.code (Classical.choose (hP 7 (by native_decide))) :=
  Classical.choose_spec (hP 7 (by native_decide))
theorem placed_Keccak256WordsOfHashWords : Placed Vm.Keccak256WordsOfHashWords.code (Classical.choose (hP 8 (by native_decide))) :=
  Classical.choose_spec (hP 8 (by native_decide))
theorem placed_Keccak256WordsOfQueryOpenings : Placed Vm.Keccak256WordsOfQueryOpenings.code (Classical.choose (hP 9 (by native_decide))) :=
  Classical.choose_spec (hP 9 (by native_decide))
theorem placed_InsertionSortOfStackOffsets : Placed Vm.InsertionSortOfStackOffsets.code (Classical.choose (hP 10 (by native_decide))) :=
  Classical.choose_spec (hP 10 (by native_decide))
theorem placed_SpongeWAbsorbNonce : Placed Vm.SpongeWAbsorbNonce.code (Classical.choose (hP 11 (by native_decide))) :=
  Classical.choose_spec (hP 11 (by native_decide))
theorem placed_SpongeWDuplexInput : Placed Vm.SpongeWDuplexInput.code (Classical.choose (hP 12 (by native_decide))) :=
  Classical.choose_spec (hP 12 (by native_decide))
theorem placed_SpongeWAbsorb : Placed Vm.SpongeWAbsorb.code (Classical.choose (hP 13 (by native_decide))) :=
  Classical.choose_spec (hP 13 (by native_decide))
theorem placed_SpongeWDuplex : Placed Vm.SpongeWDuplex.code (Classical.choose (hP 14 (by native_decide))) :=
  Classical.choose_spec (hP 14 (by native_decide))
theorem placed_SpongeWSqueeze : Placed Vm.SpongeWSqueeze.code (Classical.choose (hP 15 (by native_decide))) :=
  Classical.choose_spec (hP 15 (by native_decide))
theorem placed_BufEW30Extend : Placed Vm.BufEW30Extend.code (Classical.choose (hP 16 (by native_decide))) :=
  Classical.choose_spec (hP 16 (by native_decide))
theorem placed_BufEW36Extend : Placed Vm.BufEW36Extend.code (Classical.choose (hP 17 (by native_decide))) :=
  Classical.choose_spec (hP 17 (by native_decide))
theorem placed_BufEW63Extend : Placed Vm.BufEW63Extend.code (Classical.choose (hP 18 (by native_decide))) :=
  Classical.choose_spec (hP 18 (by native_decide))
theorem placed_BufEW67Extend : Placed Vm.BufEW67Extend.code (Classical.choose (hP 19 (by native_decide))) :=
  Classical.choose_spec (hP 19 (by native_decide))
theorem placed_BasisWEval : Placed Vm.BasisWEval.code (Classical.choose (hP 20 (by native_decide))) :=
  Classical.choose_spec (hP 20 (by native_decide))
theorem placed_EWMul : Placed Vm.EWMul.code (Classical.choose (hP 21 (by native_decide))) :=
  Classical.choose_spec (hP 21 (by native_decide))
theorem placed_EWSquare : Placed Vm.EWSquare.code (Classical.choose (hP 22 (by native_decide))) :=
  Classical.choose_spec (hP 22 (by native_decide))
theorem placed_EWSqIter : Placed Vm.EWSqIter.code (Classical.choose (hP 23 (by native_decide))) :=
  Classical.choose_spec (hP 23 (by native_decide))
theorem placed_ProgramBlockValue : Placed Vm.ProgramBlockValue.code (Classical.choose (hP 24 (by native_decide))) :=
  Classical.choose_spec (hP 24 (by native_decide))
theorem placed_ProgramEvaluate : Placed Vm.ProgramEvaluate.code (Classical.choose (hP 25 (by native_decide))) :=
  Classical.choose_spec (hP 25 (by native_decide))
theorem placed_TStateBackDigest : Placed Vm.TStateBackDigest.code (Classical.choose (hP 26 (by native_decide))) :=
  Classical.choose_spec (hP 26 (by native_decide))
theorem placed_TStateClimbLevel : Placed Vm.TStateClimbLevel.code (Classical.choose (hP 27 (by native_decide))) :=
  Classical.choose_spec (hP 27 (by native_decide))
theorem placed_TStateNextScalar : Placed Vm.TStateNextScalar.code (Classical.choose (hP 28 (by native_decide))) :=
  Classical.choose_spec (hP 28 (by native_decide))
theorem placed_TStateReadScalar : Placed Vm.TStateReadScalar.code (Classical.choose (hP 29 (by native_decide))) :=
  Classical.choose_spec (hP 29 (by native_decide))
theorem placed_TStateReadScalars : Placed Vm.TStateReadScalars.code (Classical.choose (hP 30 (by native_decide))) :=
  Classical.choose_spec (hP 30 (by native_decide))
theorem placed_TStateQueryOpenings : Placed Vm.TStateQueryOpenings.code (Classical.choose (hP 31 (by native_decide))) :=
  Classical.choose_spec (hP 31 (by native_decide))
theorem placed_TStateReadCommitment : Placed Vm.TStateReadCommitment.code (Classical.choose (hP 32 (by native_decide))) :=
  Classical.choose_spec (hP 32 (by native_decide))
theorem placed_TStateReadDigest : Placed Vm.TStateReadDigest.code (Classical.choose (hP 33 (by native_decide))) :=
  Classical.choose_spec (hP 33 (by native_decide))
theorem placed_TStateSampleChallenges : Placed Vm.TStateSampleChallenges.code (Classical.choose (hP 34 (by native_decide))) :=
  Classical.choose_spec (hP 34 (by native_decide))
theorem placed_TStateSumcheckRoundPoly : Placed Vm.TStateSumcheckRoundPoly.code (Classical.choose (hP 35 (by native_decide))) :=
  Classical.choose_spec (hP 35 (by native_decide))
theorem placed_TStateGrind : Placed Vm.TStateGrind.code (Classical.choose (hP 36 (by native_decide))) :=
  Classical.choose_spec (hP 36 (by native_decide))
theorem placed_FormBufAddScaled : Placed Vm.FormBufAddScaled.code (Classical.choose (hP 37 (by native_decide))) :=
  Classical.choose_spec (hP 37 (by native_decide))
theorem placed_FormBufAddTerm : Placed Vm.FormBufAddTerm.code (Classical.choose (hP 38 (by native_decide))) :=
  Classical.choose_spec (hP 38 (by native_decide))
theorem placed_ScaledMul : Placed Vm.ScaledMul.code (Classical.choose (hP 39 (by native_decide))) :=
  Classical.choose_spec (hP 39 (by native_decide))
theorem placed_ScaledFill : Placed Vm.ScaledFill.code (Classical.choose (hP 40 (by native_decide))) :=
  Classical.choose_spec (hP 40 (by native_decide))
theorem placed_LayoutWPlacement : Placed Vm.LayoutWPlacement.code (Classical.choose (hP 41 (by native_decide))) :=
  Classical.choose_spec (hP 41 (by native_decide))
theorem placed_RowsLeaf : Placed Vm.RowsLeaf.code (Classical.choose (hP 42 (by native_decide))) :=
  Classical.choose_spec (hP 42 (by native_decide))
theorem placed_FirstClaim : Placed Vm.FirstClaim.code (Classical.choose (hP 43 (by native_decide))) :=
  Classical.choose_spec (hP 43 (by native_decide))
theorem placed_KeccakOpen : Placed Vm.KeccakOpen.code (Classical.choose (hP 44 (by native_decide))) :=
  Classical.choose_spec (hP 44 (by native_decide))
theorem placed_KeccakPhase : Placed Vm.KeccakPhase.code (Classical.choose (hP 45 (by native_decide))) :=
  Classical.choose_spec (hP 45 (by native_decide))
theorem placed_SlotWeights : Placed Vm.SlotWeights.code (Classical.choose (hP 46 (by native_decide))) :=
  Classical.choose_spec (hP 46 (by native_decide))
theorem placed_VerifyLayer : Placed Vm.VerifyLayer.code (Classical.choose (hP 47 (by native_decide))) :=
  Classical.choose_spec (hP 47 (by native_decide))
theorem placed_VerifyKeccak : Placed Vm.VerifyKeccak.code (Classical.choose (hP 48 (by native_decide))) :=
  Classical.choose_spec (hP 48 (by native_decide))
theorem placed_InstanceWeights : Placed Vm.InstanceWeights.code (Classical.choose (hP 49 (by native_decide))) :=
  Classical.choose_spec (hP 49 (by native_decide))
theorem placed_LinearTranspose : Placed Vm.LinearTranspose.code (Classical.choose (hP 50 (by native_decide))) :=
  Classical.choose_spec (hP 50 (by native_decide))
theorem placed_KeccakPi : Placed Vm.KeccakPi.code (Classical.choose (hP 51 (by native_decide))) :=
  Classical.choose_spec (hP 51 (by native_decide))
theorem placed_TranscriptInsD : Placed Vm.TranscriptInsD.code (Classical.choose (hP 52 (by native_decide))) :=
  Classical.choose_spec (hP 52 (by native_decide))
theorem placed_RingSwitch : Placed Vm.RingSwitch.code (Classical.choose (hP 53 (by native_decide))) :=
  Classical.choose_spec (hP 53 (by native_decide))
theorem placed_RingTarget : Placed Vm.RingTarget.code (Classical.choose (hP 54 (by native_decide))) :=
  Classical.choose_spec (hP 54 (by native_decide))
theorem placed_RingCoefficients : Placed Vm.RingCoefficients.code (Classical.choose (hP 55 (by native_decide))) :=
  Classical.choose_spec (hP 55 (by native_decide))
theorem placed_RingPsi : Placed Vm.RingPsi.code (Classical.choose (hP 56 (by native_decide))) :=
  Classical.choose_spec (hP 56 (by native_decide))
theorem placed_BlockForm : Placed Vm.BlockForm.code (Classical.choose (hP 57 (by native_decide))) :=
  Classical.choose_spec (hP 57 (by native_decide))
theorem placed_BusLayout : Placed Vm.BusLayout.code (Classical.choose (hP 58 (by native_decide))) :=
  Classical.choose_spec (hP 58 (by native_decide))
theorem placed_Fingerprints : Placed Vm.Fingerprints.code (Classical.choose (hP 59 (by native_decide))) :=
  Classical.choose_spec (hP 59 (by native_decide))
theorem placed_AccumulateSide : Placed Vm.AccumulateSide.code (Classical.choose (hP 60 (by native_decide))) :=
  Classical.choose_spec (hP 60 (by native_decide))
theorem placed_VerifyBusBalance : Placed Vm.VerifyBusBalance.code (Classical.choose (hP 61 (by native_decide))) :=
  Classical.choose_spec (hP 61 (by native_decide))
theorem placed_GkrLayers : Placed Vm.GkrLayers.code (Classical.choose (hP 62 (by native_decide))) :=
  Classical.choose_spec (hP 62 (by native_decide))
theorem placed_VerifyGkrGrandProducts : Placed Vm.VerifyGkrGrandProducts.code (Classical.choose (hP 63 (by native_decide))) :=
  Classical.choose_spec (hP 63 (by native_decide))
theorem placed_GkrStep : Placed Vm.GkrStep.code (Classical.choose (hP 64 (by native_decide))) :=
  Classical.choose_spec (hP 64 (by native_decide))
theorem placed_GlueLevel : Placed Vm.GlueLevel.code (Classical.choose (hP 65 (by native_decide))) :=
  Classical.choose_spec (hP 65 (by native_decide))
theorem placed_GluedEval : Placed Vm.GluedEval.code (Classical.choose (hP 66 (by native_decide))) :=
  Classical.choose_spec (hP 66 (by native_decide))
theorem placed_NextLevel : Placed Vm.NextLevel.code (Classical.choose (hP 67 (by native_decide))) :=
  Classical.choose_spec (hP 67 (by native_decide))
theorem placed_NovelEval : Placed Vm.NovelEval.code (Classical.choose (hP 68 (by native_decide))) :=
  Classical.choose_spec (hP 68 (by native_decide))
theorem placed_QueryBits : Placed Vm.QueryBits.code (Classical.choose (hP 69 (by native_decide))) :=
  Classical.choose_spec (hP 69 (by native_decide))
theorem placed_FinalLevel : Placed Vm.FinalLevel.code (Classical.choose (hP 70 (by native_decide))) :=
  Classical.choose_spec (hP 70 (by native_decide))
theorem placed_FoldRounds : Placed Vm.FoldRounds.code (Classical.choose (hP 71 (by native_decide))) :=
  Classical.choose_spec (hP 71 (by native_decide))
theorem placed_WhirLevels : Placed Vm.WhirLevels.code (Classical.choose (hP 72 (by native_decide))) :=
  Classical.choose_spec (hP 72 (by native_decide))
theorem placed_InducedWeight : Placed Vm.InducedWeight.code (Classical.choose (hP 73 (by native_decide))) :=
  Classical.choose_spec (hP 73 (by native_decide))
theorem placed_SampleQueries : Placed Vm.SampleQueries.code (Classical.choose (hP 74 (by native_decide))) :=
  Classical.choose_spec (hP 74 (by native_decide))
theorem placed_SubspaceTable : Placed Vm.SubspaceTable.code (Classical.choose (hP 75 (by native_decide))) :=
  Classical.choose_spec (hP 75 (by native_decide))
theorem placed_SubspaceAtTable : Placed Vm.SubspaceAtTable.code (Classical.choose (hP 76 (by native_decide))) :=
  Classical.choose_spec (hP 76 (by native_decide))
theorem placed_VerifyStackedOpening : Placed Vm.VerifyStackedOpening.code (Classical.choose (hP 77 (by native_decide))) :=
  Classical.choose_spec (hP 77 (by native_decide))
theorem placed_Ladder : Placed Vm.Ladder.code (Classical.choose (hP 78 (by native_decide))) :=
  Classical.choose_spec (hP 78 (by native_decide))
theorem placed_FoldRow : Placed Vm.FoldRow.code (Classical.choose (hP 79 (by native_decide))) :=
  Classical.choose_spec (hP 79 (by native_decide))
theorem placed_LanesOf : Placed Vm.LanesOf.code (Classical.choose (hP 80 (by native_decide))) :=
  Classical.choose_spec (hP 80 (by native_decide))
theorem placed_BitLength : Placed Vm.BitLength.code (Classical.choose (hP 81 (by native_decide))) :=
  Classical.choose_spec (hP 81 (by native_decide))
theorem placed_IndexMleFrom : Placed Vm.IndexMleFrom.code (Classical.choose (hP 82 (by native_decide))) :=
  Classical.choose_spec (hP 82 (by native_decide))
theorem placed_PaddingWeight : Placed Vm.PaddingWeight.code (Classical.choose (hP 83 (by native_decide))) :=
  Classical.choose_spec (hP 83 (by native_decide))
theorem placed_SelectorPoint : Placed Vm.SelectorPoint.code (Classical.choose (hP 84 (by native_decide))) :=
  Classical.choose_spec (hP 84 (by native_decide))
theorem placed_FieldEqKernelScaled : Placed Vm.FieldEqKernelScaled.code (Classical.choose (hP 85 (by native_decide))) :=
  Classical.choose_spec (hP 85 (by native_decide))
theorem placed_Dot : Placed Vm.Dot.code (Classical.choose (hP 86 (by native_decide))) :=
  Classical.choose_spec (hP 86 (by native_decide))
theorem placed_Kinv : Placed Vm.Kinv.code (Classical.choose (hP 87 (by native_decide))) :=
  Classical.choose_spec (hP 87 (by native_decide))
theorem placed_Kmul : Placed Vm.Kmul.code (Classical.choose (hP 88 (by native_decide))) :=
  Classical.choose_spec (hP 88 (by native_decide))
theorem placed_Clmul : Placed Vm.Clmul.code (Classical.choose (hP 89 (by native_decide))) :=
  Classical.choose_spec (hP 89 (by native_decide))
theorem placed_Kpow : Placed Vm.Kpow.code (Classical.choose (hP 90 (by native_decide))) :=
  Classical.choose_spec (hP 90 (by native_decide))
theorem placed_SumE : Placed Vm.SumE.code (Classical.choose (hP 91 (by native_decide))) :=
  Classical.choose_spec (hP 91 (by native_decide))
theorem placed_Powers : Placed Vm.Powers.code (Classical.choose (hP 92 (by native_decide))) :=
  Classical.choose_spec (hP 92 (by native_decide))
theorem placed_ProdE : Placed Vm.ProdE.code (Classical.choose (hP 93 (by native_decide))) :=
  Classical.choose_spec (hP 93 (by native_decide))
theorem placed_EqEval : Placed Vm.EqEval.code (Classical.choose (hP 94 (by native_decide))) :=
  Classical.choose_spec (hP 94 (by native_decide))
theorem placed_FieldKsquare : Placed Vm.FieldKsquare.code (Classical.choose (hP 95 (by native_decide))) :=
  Classical.choose_spec (hP 95 (by native_decide))
theorem placed_EqKernel : Placed Vm.EqKernel.code (Classical.choose (hP 96 (by native_decide))) :=
  Classical.choose_spec (hP 96 (by native_decide))
theorem placed_PolyEval : Placed Vm.PolyEval.code (Classical.choose (hP 97 (by native_decide))) :=
  Classical.choose_spec (hP 97 (by native_decide))
theorem placed_PushClaim : Placed Vm.PushClaim.code (Classical.choose (hP 98 (by native_decide))) :=
  Classical.choose_spec (hP 98 (by native_decide))
theorem placed_RingWeight : Placed Vm.RingWeight.code (Classical.choose (hP 99 (by native_decide))) :=
  Classical.choose_spec (hP 99 (by native_decide))
theorem placed_CommitStack : Placed Vm.CommitStack.code (Classical.choose (hP 100 (by native_decide))) :=
  Classical.choose_spec (hP 100 (by native_decide))
theorem placed_ColumnWeight : Placed Vm.ColumnWeight.code (Classical.choose (hP 101 (by native_decide))) :=
  Classical.choose_spec (hP 101 (by native_decide))
theorem placed_RingClaimWeight : Placed Vm.RingClaimWeight.code (Classical.choose (hP 102 (by native_decide))) :=
  Classical.choose_spec (hP 102 (by native_decide))
theorem placed_ReadOod : Placed Vm.ReadOod.code (Classical.choose (hP 103 (by native_decide))) :=
  Classical.choose_spec (hP 103 (by native_decide))
theorem placed_KeccakF : Placed Vm.KeccakF.code (Classical.choose (hP 104 (by native_decide))) :=
  Classical.choose_spec (hP 104 (by native_decide))
theorem placed_HashPair : Placed Vm.HashPair.code (Classical.choose (hP 105 (by native_decide))) :=
  Classical.choose_spec (hP 105 (by native_decide))
theorem placed_FormTerms : Placed Vm.FormTerms.code (Classical.choose (hP 106 (by native_decide))) :=
  Classical.choose_spec (hP 106 (by native_decide))
theorem placed_StackPoint : Placed Vm.StackPoint.code (Classical.choose (hP 107 (by native_decide))) :=
  Classical.choose_spec (hP 107 (by native_decide))
theorem placed_BuildLayout : Placed Vm.BuildLayout.code (Classical.choose (hP 108 (by native_decide))) :=
  Classical.choose_spec (hP 108 (by native_decide))
theorem placed_ColumnKappas : Placed Vm.ColumnKappas.code (Classical.choose (hP 109 (by native_decide))) :=
  Classical.choose_spec (hP 109 (by native_decide))
theorem placed_PlacementsOf : Placed Vm.PlacementsOf.code (Classical.choose (hP 110 (by native_decide))) :=
  Classical.choose_spec (hP 110 (by native_decide))
theorem placed_StackOffsets : Placed Vm.StackOffsets.code (Classical.choose (hP 111 (by native_decide))) :=
  Classical.choose_spec (hP 111 (by native_decide))
theorem placed_ReadAnnouncedSizes : Placed Vm.ReadAnnouncedSizes.code (Classical.choose (hP 112 (by native_decide))) :=
  Classical.choose_spec (hP 112 (by native_decide))
theorem placed_Evaluate : Placed Vm.Evaluate.code (Classical.choose (hP 113 (by native_decide))) :=
  Classical.choose_spec (hP 113 (by native_decide))
theorem placed_TablePhase : Placed Vm.TablePhase.code (Classical.choose (hP 114 (by native_decide))) :=
  Classical.choose_spec (hP 114 (by native_decide))
theorem placed_TableTerms : Placed Vm.TableTerms.code (Classical.choose (hP 115 (by native_decide))) :=
  Classical.choose_spec (hP 115 (by native_decide))
theorem placed_TableWeights : Placed Vm.TableWeights.code (Classical.choose (hP 116 (by native_decide))) :=
  Classical.choose_spec (hP 116 (by native_decide))
theorem placed_TableSumcheck : Placed Vm.TableSumcheck.code (Classical.choose (hP 117 (by native_decide))) :=
  Classical.choose_spec (hP 117 (by native_decide))
theorem placed_PublicInputPhase : Placed Vm.PublicInputPhase.code (Classical.choose (hP 118 (by native_decide))) :=
  Classical.choose_spec (hP 118 (by native_decide))
theorem placed_TableColumnClaims : Placed Vm.TableColumnClaims.code (Classical.choose (hP 119 (by native_decide))) :=
  Classical.choose_spec (hP 119 (by native_decide))
theorem placed_VerifyExecution : Placed Vm.VerifyExecution.code (Classical.choose (hP 120 (by native_decide))) :=
  Classical.choose_spec (hP 120 (by native_decide))
theorem placed_Seed : Placed Vm.Seed.code (Classical.choose (hP 121 (by native_decide))) :=
  Classical.choose_spec (hP 121 (by native_decide))
theorem placed_Verify : Placed Vm.Verify.code (Classical.choose (hP 122 (by native_decide))) :=
  Classical.choose_spec (hP 122 (by native_decide))
theorem placed_KinvSq : Placed Vm.KinvSq.code (Classical.choose (hP 123 (by native_decide))) :=
  Classical.choose_spec (hP 123 (by native_decide))
theorem placed_LeanvmVerify : Placed Vm.LeanvmVerify.code (Classical.choose (hP 0 (by native_decide))) :=
  Classical.choose_spec (hP 0 (by native_decide))
theorem placed_Memcpy : Placed Vm.Memcpy.code (Classical.choose (hP 124 (by native_decide))) :=
  Classical.choose_spec (hP 124 (by native_decide))
theorem placed_Memset : Placed Vm.Memset.code (Classical.choose (hP 125 (by native_decide))) :=
  Classical.choose_spec (hP 125 (by native_decide))

end

end

end NativeRustcVmX64.Placement

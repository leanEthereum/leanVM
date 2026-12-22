module

public import NativeRustcVmX64.Mem
public import NativeRustcVmX64.Placed
public import NativeRustcVmX64.Field.Kmul
public import NativeRustcVmX64.Field.Clmul
public import NativeRustcVmX64.Field.EWMul
public import NativeRustcVmX64.Field.Ksquare
public import NativeRustcVmX64.Field.EWSquare
public import NativeRustcVmX64.Field.KinvSq
public import NativeRustcVmX64.Field.Kinv
public import NativeRustcVmX64.Field.Kpow
public import NativeRustcVmX64.Field.EWSqIter
public import NativeRustcVmX64.Field.BitLength
public import NativeRustcVmX64.Field.ScaledFill
public import NativeRustcVmX64.Field.ScaledMul
public import NativeRustcVmX64.Field.EqKernelScaled
public import NativeRustcVmX64.Arrays.Dot
public import NativeRustcVmX64.Arrays.EqEval
public import NativeRustcVmX64.Arrays.Powers
public import NativeRustcVmX64.Arrays.PolyEval
public import NativeRustcVmX64.Arrays.IndexMleFrom
public import NativeRustcVmX64.Arrays.EqEvalFn
public import NativeRustcVmX64.Arrays.SumE
public import NativeRustcVmX64.Arrays.ProdE
public import NativeRustcVmX64.Arrays.BufEW30Extend
public import NativeRustcVmX64.Arrays.BufEW36Extend
public import NativeRustcVmX64.Arrays.BufEW63Extend
public import NativeRustcVmX64.Arrays.BufEW67Extend
public import NativeRustcVmX64.Arrays.MultilinearEvalByOfMultilinearEval.Spec
public import NativeRustcVmX64.Arrays.EqKernel
public import NativeRustcVmX64.Arrays.SelectorPoint
public import NativeRustcVmX64.Arrays.PaddingWeight
public import NativeRustcVmX64.Keccak.KeccakF
public import NativeRustcVmX64.Keccak.HashPair
public import NativeRustcVmX64.Keccak.WordsHash
public import NativeRustcVmX64.Transcript.DuplexInput
public import NativeRustcVmX64.Transcript.Duplex
public import NativeRustcVmX64.Transcript.Absorb
public import NativeRustcVmX64.Transcript.Squeeze
public import NativeRustcVmX64.Transcript.AbsorbNonce
public import NativeRustcVmX64.Transcript.NextScalar
public import NativeRustcVmX64.Transcript.ReadDigest
public import NativeRustcVmX64.Transcript.ReadScalar
public import NativeRustcVmX64.Transcript.ReadScalars
public import NativeRustcVmX64.Transcript.SampleChallenges
public import NativeRustcVmX64.Transcript.Grind
public import NativeRustcVmX64.Transcript.ReadCommitment
public import NativeRustcVmX64.Transcript.BackDigest
public import NativeRustcVmX64.Program.BlockValue

/-!
# The call tree's leaves, placed in `leanvm_verify`'s program

Each proved contract of `field.rs`, the arrays, `keccak.rs`, `transcript.rs`'s sponge and reads,
`Program::block_value`, `memcpy` and `memset`, instantiated at its function's place in `Vm.code`
(`Placement.placed_<Fn> hP`) and with its callees' instantiated contracts, in the form its callers
take it.
-/

namespace NativeRustcVmX64.Assembly

open NativeRustcX64 NativeRustcVmX64.Placement NativeRustcVm.Transcript NativeVm.Model

public section

variable [Host] (hP : VmAsm.Statement.X64.AllPlaced)
include hP

theorem memcpy : Spec (Kraken.label! NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost :=
  Mem.memcpy_spec (placed_Memcpy hP)

theorem memset : Spec (Kraken.label! NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost :=
  Mem.memset_spec (placed_Memset hP)

/-! ## `field.rs` -/

theorem kmul : Spec (Kraken.label! NativeRustcVmX64.Vm.Kmul.entryLabel) KmulPre KmulPost :=
  Field.Kmul.kmul_spec (placed_Kmul hP)

theorem clmul : Spec (Kraken.label! NativeRustcVmX64.Vm.Clmul.entryLabel) ClmulPre ClmulPost :=
  Field.Clmul.clmul_spec (placed_Clmul hP)

theorem ewMul : Spec (Kraken.label! NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost :=
  Field.EWMul.ewMul_spec (placed_EWMul hP) (clmul hP)

theorem ksquare : Spec (Kraken.label! NativeRustcVmX64.Vm.FieldKsquare.entryLabel) KsquarePre KsquarePost :=
  Field.Ksquare.ksquare_spec (placed_FieldKsquare hP)

theorem ewSquare : Spec (Kraken.label! NativeRustcVmX64.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost :=
  Field.EWSquare.ewSquare_spec (placed_EWSquare hP) (ksquare hP)

theorem kinvSq : Spec (Kraken.label! NativeRustcVmX64.Vm.KinvSq.entryLabel) KinvSqPre KinvSqPost :=
  Field.KinvSq.kinvSq_spec (placed_KinvSq hP) (ksquare hP)

theorem kinv : Spec (Kraken.label! NativeRustcVmX64.Vm.Kinv.entryLabel) KinvPre KinvPost :=
  Field.Kinv.kinv_spec (placed_Kinv hP) (kmul hP) (kinvSq hP)

theorem kpow : Spec (Kraken.label! NativeRustcVmX64.Vm.Kpow.entryLabel) KpowPre KpowPost :=
  Field.Kpow.kpow_spec (placed_Kpow hP) (kmul hP) (ksquare hP)

theorem ewSqIter : Spec (Kraken.label! NativeRustcVmX64.Vm.EWSqIter.entryLabel) EWSqIterPre EWSqIterPost :=
  Field.EWSqIter.ewSqIter_spec (placed_EWSqIter hP) (ewSquare hP)

theorem bitLength : Spec (Kraken.label! NativeRustcVmX64.Vm.BitLength.entryLabel) BitLengthPre BitLengthPost :=
  Field.BitLength.bitLength_spec (placed_BitLength hP)

theorem scaledFill : Spec (Kraken.label! NativeRustcVmX64.Vm.ScaledFill.entryLabel) ScaledFillPre ScaledFillPost :=
  Field.ScaledFill.scaledFill_spec (placed_ScaledFill hP)

theorem scaledMul : Spec (Kraken.label! NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost :=
  Field.ScaledMul.scaledMul_spec (placed_ScaledMul hP)

/-! ## Arrays -/

theorem dot : Spec (Kraken.label! NativeRustcVmX64.Vm.Dot.entryLabel) DotPre DotPost :=
  Arrays.Dot.dot_spec (placed_Dot hP) (ewMul hP)

theorem eqEval : Spec (Kraken.label! NativeRustcVmX64.Vm.EqEval.entryLabel) EqEvalPre EqEvalPost :=
  Arrays.EqEval.eqEval_spec (placed_EqEval hP) (ewMul hP)

theorem polyEval : Spec (Kraken.label! NativeRustcVmX64.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost :=
  Arrays.PolyEval.polyEval_spec (placed_PolyEval hP) (ewMul hP)

theorem indexMleFrom :
    Spec (Kraken.label! NativeRustcVmX64.Vm.IndexMleFrom.entryLabel) IndexMleFromPre IndexMleFromPost :=
  Arrays.IndexMleFrom.indexMleFrom_spec (placed_IndexMleFrom hP) (ewMul hP) (ewSquare hP)

theorem paddingWeight :
    Spec (Kraken.label! NativeRustcVmX64.Vm.PaddingWeight.entryLabel) PaddingWeightPre PaddingWeightPost :=
  Arrays.PaddingWeight.paddingWeight_spec (placed_PaddingWeight hP) (ewMul hP)

theorem powers : Spec (Kraken.label! NativeRustcVmX64.Vm.Powers.entryLabel) PowersPre PowersPost :=
  Arrays.Powers.powers_spec (placed_Powers hP) (ewMul hP)

theorem eqEvalFn : Spec (Kraken.label! NativeRustcVmX64.Vm.EqEvalFnOfProgramEvaluate.entryLabel)
    EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost :=
  Arrays.EqEvalFn.eqEvalFn_spec (placed_EqEvalFnOfProgramEvaluate hP) (ewMul hP)

theorem prodE : Spec (Kraken.label! NativeRustcVmX64.Vm.ProdE.entryLabel) ProdEPre ProdEPost :=
  Arrays.ProdE.prodE_spec (placed_ProdE hP) (ewMul hP)

theorem sumE : Spec (Kraken.label! NativeRustcVmX64.Vm.SumE.entryLabel) SumEPre SumEPost :=
  Arrays.SumE.sumE_spec (placed_SumE hP)

theorem bufEW30Extend :
    Spec (Kraken.label! NativeRustcVmX64.Vm.BufEW30Extend.entryLabel) (BufEWExtendPre 30) (BufEWExtendPost 30) :=
  Arrays.BufEW30Extend.bufEW30Extend_spec (placed_BufEW30Extend hP)

theorem bufEW36Extend :
    Spec (Kraken.label! NativeRustcVmX64.Vm.BufEW36Extend.entryLabel) (BufEWExtendPre 36) (BufEWExtendPost 36) :=
  Arrays.BufEW36Extend.bufEW36Extend_spec (placed_BufEW36Extend hP)

theorem bufEW63Extend :
    Spec (Kraken.label! NativeRustcVmX64.Vm.BufEW63Extend.entryLabel) (BufEWExtendPre 63) (BufEWExtendPost 63) :=
  Arrays.BufEW63Extend.bufEW63Extend_spec (placed_BufEW63Extend hP)

theorem bufEW67Extend :
    Spec (Kraken.label! NativeRustcVmX64.Vm.BufEW67Extend.entryLabel) (BufEWExtendPre 67) (BufEWExtendPost 67) :=
  Arrays.BufEW67Extend.bufEW67Extend_spec (placed_BufEW67Extend hP)

theorem eqKernel : Spec (Kraken.label! NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost :=
  Arrays.EqKernel.eqKernel_spec (placed_EqKernel hP) (ewMul hP)

theorem eqKernelScaled :
    Spec (Kraken.label! NativeRustcVmX64.Vm.FieldEqKernelScaled.entryLabel) EqKernelScaledPre
      EqKernelScaledPost :=
  Field.EqKernelScaled.eqKernelScaled_spec (placed_FieldEqKernelScaled hP) (eqKernel hP)
    (scaledFill hP) (scaledMul hP)

theorem selectorPoint :
    Spec (Kraken.label! NativeRustcVmX64.Vm.SelectorPoint.entryLabel) SelectorPointPre SelectorPointPost :=
  Arrays.SelectorPoint.selectorPoint_spec (placed_SelectorPoint hP)

theorem mleOfMultilinearEval :
    Spec (Kraken.label! NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
      MleOfMultilinearEvalPre MleOfMultilinearEvalPost :=
  Arrays.MleOfMultilinearEval.mleOfMultilinearEval_spec
    (placed_MultilinearEvalByOfMultilinearEval hP) (ewMul hP)

/-! ## `keccak.rs` -/

theorem keccakF : Spec (Kraken.label! NativeRustcVmX64.Vm.KeccakF.entryLabel) KeccakFPre KeccakFPost :=
  keccakF_spec (placed_KeccakF hP) (memcpy hP)

theorem keccak256WordsHash :
    Spec (Kraken.label! NativeRustcVmX64.Vm.Keccak256WordsOfHashWords.entryLabel) Keccak256WordsHashPre
      Keccak256WordsHashPost :=
  WordsHash.keccak256WordsHash_spec (placed_Keccak256WordsOfHashWords hP) (keccakF hP)

theorem hashPair : Spec (Kraken.label! NativeRustcVmX64.Vm.HashPair.entryLabel) HashPairPre HashPairPost :=
  HashPairRun.hashPair_spec (placed_HashPair hP) (keccak256WordsHash hP)

/-! ## `transcript.rs` -/

theorem duplexInput : ∀ sp, Spec (Kraken.label! NativeRustcVmX64.Vm.SpongeWDuplexInput.entryLabel)
    (DuplexInputPre sp) (DuplexInputPost sp) :=
  Transcript.DuplexInput.duplexInput_spec (placed_SpongeWDuplexInput hP)

theorem duplex :
    ∀ sp, Spec (Kraken.label! NativeRustcVmX64.Vm.SpongeWDuplex.entryLabel) (DuplexPre sp) (DuplexPost sp) :=
  Transcript.Duplex.duplex_spec (placed_SpongeWDuplex hP) (duplexInput hP) (keccakF hP)

theorem absorb :
    ∀ sp x, Spec (Kraken.label! NativeRustcVmX64.Vm.SpongeWAbsorb.entryLabel) (AbsorbPre sp x) (AbsorbPost sp x) :=
  Transcript.Absorb.absorb_spec (placed_SpongeWAbsorb hP) (duplex hP)

theorem squeeze :
    ∀ sp, Spec (Kraken.label! NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp) :=
  Transcript.Squeeze.squeeze_spec (placed_SpongeWSqueeze hP) (duplex hP)

theorem absorbNonce : ∀ sp x, Spec (Kraken.label! NativeRustcVmX64.Vm.SpongeWAbsorbNonce.entryLabel)
    (AbsorbNoncePre sp x) (AbsorbNoncePost sp x) :=
  Transcript.AbsorbNonce.absorbNonce_spec (placed_SpongeWAbsorbNonce hP) (absorb hP) (duplex hP)

theorem nextScalar : ∀ a s, Spec (Kraken.label! NativeRustcVmX64.Vm.TStateNextScalar.entryLabel)
    (NextScalarPre a s) (NextScalarPost a s) :=
  Transcript.NextScalar.nextScalar_spec (placed_TStateNextScalar hP)

theorem readScalar : ∀ a s, Spec (Kraken.label! NativeRustcVmX64.Vm.TStateReadScalar.entryLabel)
    (ReadScalarPre a s) (ReadScalarPost a s) :=
  Transcript.ReadScalar.readScalar_spec (placed_TStateReadScalar hP) (nextScalar hP) (absorb hP)

theorem readScalars : ∀ a s, Spec (Kraken.label! NativeRustcVmX64.Vm.TStateReadScalars.entryLabel)
    (ReadScalarsPre a s) (ReadScalarsPost a s) :=
  Transcript.ReadScalars.readScalars_spec (placed_TStateReadScalars hP) (readScalar hP)

theorem sampleChallenges : ∀ a s, Spec (Kraken.label! NativeRustcVmX64.Vm.TStateSampleChallenges.entryLabel)
    (SampleChallengesPre a s) (SampleChallengesPost a s) :=
  Transcript.SampleChallenges.sampleChallenges_spec (placed_TStateSampleChallenges hP)
    (squeeze hP)

theorem grind :
    ∀ a s, Spec (Kraken.label! NativeRustcVmX64.Vm.TStateGrind.entryLabel) (GrindPre a s) (GrindPost a s) :=
  Transcript.Grind.grind_spec (placed_TStateGrind hP) (nextScalar hP) (absorbNonce hP)

theorem readDigest : ∀ a s, Spec (Kraken.label! NativeRustcVmX64.Vm.TStateReadDigest.entryLabel)
    (ReadDigestPre a s) (ReadDigestPost a s) :=
  Transcript.ReadDigest.readDigest_spec (placed_TStateReadDigest hP) (absorb hP)

theorem readCommitment : ∀ a s, Spec (Kraken.label! NativeRustcVmX64.Vm.TStateReadCommitment.entryLabel)
    (ReadCommitmentPre a s) (ReadCommitmentPost a s) :=
  Transcript.ReadCommitment.readCommitment_spec (placed_TStateReadCommitment hP) (readDigest hP)

theorem backDigest : ∀ a s, Spec (Kraken.label! NativeRustcVmX64.Vm.TStateBackDigest.entryLabel)
    (BackDigestPre a s) (BackDigestPost a s) :=
  Transcript.BackDigest.backDigest_spec (placed_TStateBackDigest hP)

/-! ## `program.rs` -/

theorem programBlockValue : Spec (Kraken.label! NativeRustcVmX64.Vm.ProgramBlockValue.entryLabel)
    ProgramBlockValuePre ProgramBlockValuePost :=
  Program.BlockValue.programBlockValue_spec (placed_ProgramBlockValue hP) (kmul hP)

end

end NativeRustcVmX64.Assembly

module

public import NativeRustcVmArm.Mem
public import NativeRustcVmArm.Placed
public import NativeRustcVmArm.Field.Kmul
public import NativeRustcVmArm.Field.Clmul
public import NativeRustcVmArm.Field.EWMul
public import NativeRustcVmArm.Field.Ksquare
public import NativeRustcVmArm.Field.EWSquare
public import NativeRustcVmArm.Field.KinvSq
public import NativeRustcVmArm.Field.Kinv
public import NativeRustcVmArm.Field.Kpow
public import NativeRustcVmArm.Field.EWSqIter
public import NativeRustcVmArm.Field.BitLength
public import NativeRustcVmArm.Field.ScaledFill
public import NativeRustcVmArm.Field.ScaledMul
public import NativeRustcVmArm.Field.EqKernelScaled
public import NativeRustcVmArm.Arrays.Dot
public import NativeRustcVmArm.Arrays.EqEval
public import NativeRustcVmArm.Arrays.Powers
public import NativeRustcVmArm.Arrays.PolyEval
public import NativeRustcVmArm.Arrays.IndexMleFrom
public import NativeRustcVmArm.Arrays.EqEvalFn
public import NativeRustcVmArm.Arrays.SumE
public import NativeRustcVmArm.Arrays.ProdE
public import NativeRustcVmArm.Arrays.BufEW30Extend
public import NativeRustcVmArm.Arrays.BufEW36Extend
public import NativeRustcVmArm.Arrays.BufEW63Extend
public import NativeRustcVmArm.Arrays.BufEW67Extend
public import NativeRustcVmArm.Arrays.MultilinearEvalByOfMultilinearEval
public import NativeRustcVmArm.Arrays.EqKernel
public import NativeRustcVmArm.Arrays.SelectorPoint
public import NativeRustcVmArm.Arrays.PaddingWeight
public import NativeRustcVmArm.Keccak.KeccakF
public import NativeRustcVmArm.Keccak.HashPair
public import NativeRustcVmArm.Keccak.WordsHash
public import NativeRustcVmArm.Transcript.DuplexInput
public import NativeRustcVmArm.Transcript.Duplex
public import NativeRustcVmArm.Transcript.Absorb
public import NativeRustcVmArm.Transcript.Squeeze
public import NativeRustcVmArm.Transcript.AbsorbNonce
public import NativeRustcVmArm.Transcript.NextScalar
public import NativeRustcVmArm.Transcript.ReadScalar
public import NativeRustcVmArm.Transcript.ReadScalars
public import NativeRustcVmArm.Transcript.SampleChallenges
public import NativeRustcVmArm.Transcript.Grind
public import NativeRustcVmArm.Transcript.ReadDigest
public import NativeRustcVmArm.Transcript.ReadCommitment
public import NativeRustcVmArm.Transcript.BackDigest

/-!
# The call tree's leaves, placed in `leanvm_verify`'s program

Each proved contract of `field.rs`, the arrays, `keccak.rs`, `transcript.rs`'s sponge and reads,
`Program::block_value`, `memcpy` and `memset`, instantiated at its function's place in `Vm.code`
(`Placement.placed_<Fn> hP`) and with its callees' instantiated contracts, in the form its callers
take it.
-/

namespace NativeRustcVmArm.Assembly

open NativeRustcArm NativeRustcVmArm.Placement NativeRustcVm.Transcript NativeVm.Model

public section

variable [NativeRustcArm.Host] (hP : VmAsm.Statement.Arm.AllPlaced)
include hP

theorem memcpy : Spec (Kraken.label! NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost :=
  Mem.memcpy_spec (placed_Memcpy hP)

theorem memset : Spec (Kraken.label! NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost :=
  Mem.memset_spec (placed_Memset hP)

/-! ## `field.rs` -/

theorem kmul : Spec (Kraken.label! NativeRustcVmArm.Vm.Kmul.entryLabel) KmulPre KmulPost :=
  Field.Kmul.kmul_spec (placed_Kmul hP)

theorem clmul : Spec (Kraken.label! NativeRustcVmArm.Vm.Clmul.entryLabel) ClmulPre ClmulPost :=
  Field.Clmul.clmul_spec (placed_Clmul hP)

theorem ewMul : Spec (Kraken.label! NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost :=
  Field.EWMul.ewMul_spec (placed_EWMul hP) (clmul hP)

theorem ksquare : Spec (Kraken.label! NativeRustcVmArm.Vm.FieldKsquare.entryLabel) KsquarePre KsquarePost :=
  Field.Ksquare.ksquare_spec (placed_FieldKsquare hP)

theorem ewSquare : Spec (Kraken.label! NativeRustcVmArm.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost :=
  Field.EWSquare.ewSquare_spec (placed_EWSquare hP) (ksquare hP)

theorem kinvSq : Spec (Kraken.label! NativeRustcVmArm.Vm.KinvSq.entryLabel) KinvSqPre KinvSqPost :=
  Field.KinvSq.kinvSq_spec (placed_KinvSq hP) (ksquare hP)

theorem kinv : Spec (Kraken.label! NativeRustcVmArm.Vm.Kinv.entryLabel) KinvPre KinvPost :=
  Field.Kinv.kinv_spec (placed_Kinv hP) (kmul hP) (kinvSq hP)

theorem kpow : Spec (Kraken.label! NativeRustcVmArm.Vm.Kpow.entryLabel) KpowPre KpowPost :=
  Field.Kpow.kpow_spec (placed_Kpow hP) (kmul hP) (ksquare hP)

theorem ewSqIter : Spec (Kraken.label! NativeRustcVmArm.Vm.EWSqIter.entryLabel) EWSqIterPre EWSqIterPost :=
  Field.EWSqIter.ewSqIter_spec (placed_EWSqIter hP) (ewSquare hP)

theorem bitLength : Spec (Kraken.label! NativeRustcVmArm.Vm.BitLength.entryLabel) BitLengthPre BitLengthPost :=
  Field.BitLength.bitLength_spec (placed_BitLength hP)

theorem scaledFill : Spec (Kraken.label! NativeRustcVmArm.Vm.ScaledFill.entryLabel) ScaledFillPre ScaledFillPost :=
  Field.ScaledFill.scaledFill_spec (placed_ScaledFill hP)

theorem scaledMul : Spec (Kraken.label! NativeRustcVmArm.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost :=
  Field.ScaledMul.scaledMul_spec (placed_ScaledMul hP)

/-! ## Arrays -/

theorem dot : Spec (Kraken.label! NativeRustcVmArm.Vm.Dot.entryLabel) DotPre DotPost :=
  Arrays.Dot.dot_spec (placed_Dot hP) (ewMul hP)

theorem eqEval : Spec (Kraken.label! NativeRustcVmArm.Vm.EqEval.entryLabel) EqEvalPre EqEvalPost :=
  Arrays.EqEval.eqEval_spec (placed_EqEval hP) (ewMul hP)

theorem polyEval : Spec (Kraken.label! NativeRustcVmArm.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost :=
  Arrays.PolyEval.polyEval_spec (placed_PolyEval hP) (ewMul hP)

theorem indexMleFrom :
    Spec (Kraken.label! NativeRustcVmArm.Vm.IndexMleFrom.entryLabel) IndexMleFromPre IndexMleFromPost :=
  Arrays.IndexMleFrom.indexMleFrom_spec (placed_IndexMleFrom hP) (ewMul hP) (ewSquare hP)

theorem paddingWeight :
    Spec (Kraken.label! NativeRustcVmArm.Vm.PaddingWeight.entryLabel) PaddingWeightPre PaddingWeightPost :=
  Arrays.PaddingWeight.paddingWeight_spec (placed_PaddingWeight hP) (ewMul hP)

theorem powers : Spec (Kraken.label! NativeRustcVmArm.Vm.Powers.entryLabel) PowersPre PowersPost :=
  Arrays.Powers.powers_spec (placed_Powers hP) (ewMul hP)

theorem eqEvalFn : Spec (Kraken.label! NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate.entryLabel)
    EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost :=
  Arrays.EqEvalFn.eqEvalFn_spec (placed_EqEvalFnOfProgramEvaluate hP) (ewMul hP)

theorem prodE : Spec (Kraken.label! NativeRustcVmArm.Vm.ProdE.entryLabel) ProdEPre ProdEPost :=
  Arrays.ProdE.prodE_spec (placed_ProdE hP) (ewMul hP)

theorem sumE : Spec (Kraken.label! NativeRustcVmArm.Vm.SumE.entryLabel) SumEPre SumEPost :=
  Arrays.SumE.sumE_spec (placed_SumE hP)

theorem bufEW30Extend :
    Spec (Kraken.label! NativeRustcVmArm.Vm.BufEW30Extend.entryLabel) (BufEWExtendPre 30) (BufEWExtendPost 30) :=
  Arrays.BufEW30Extend.bufEW30Extend_spec (placed_BufEW30Extend hP)

theorem bufEW36Extend :
    Spec (Kraken.label! NativeRustcVmArm.Vm.BufEW36Extend.entryLabel) (BufEWExtendPre 36) (BufEWExtendPost 36) :=
  Arrays.BufEW36Extend.bufEW36Extend_spec (placed_BufEW36Extend hP)

theorem bufEW63Extend :
    Spec (Kraken.label! NativeRustcVmArm.Vm.BufEW63Extend.entryLabel) (BufEWExtendPre 63) (BufEWExtendPost 63) :=
  Arrays.BufEW63Extend.bufEW63Extend_spec (placed_BufEW63Extend hP)

theorem bufEW67Extend :
    Spec (Kraken.label! NativeRustcVmArm.Vm.BufEW67Extend.entryLabel) (BufEWExtendPre 67) (BufEWExtendPost 67) :=
  Arrays.BufEW67Extend.bufEW67Extend_spec (placed_BufEW67Extend hP)

theorem eqKernel : Spec (Kraken.label! NativeRustcVmArm.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost :=
  Arrays.EqKernel.eqKernel_spec (placed_EqKernel hP) (ewMul hP)

theorem eqKernelScaled : Spec (Kraken.label! NativeRustcVmArm.Vm.FieldEqKernelScaled.entryLabel)
    EqKernelScaledPre EqKernelScaledPost :=
  Field.EqKernelScaled.eqKernelScaled_spec (placed_FieldEqKernelScaled hP)
    (eqKernel hP) (scaledFill hP) (scaledMul hP)

theorem selectorPoint :
    Spec (Kraken.label! NativeRustcVmArm.Vm.SelectorPoint.entryLabel) SelectorPointPre SelectorPointPost :=
  Arrays.SelectorPoint.selectorPoint_spec (placed_SelectorPoint hP)

theorem mleOfMultilinearEval :
    Spec (Kraken.label! NativeRustcVmArm.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
      MleOfMultilinearEvalPre MleOfMultilinearEvalPost :=
  Arrays.MleOfMultilinearEval.mleOfMultilinearEval_spec
    (placed_MultilinearEvalByOfMultilinearEval hP) (ewMul hP)

/-! ## `keccak.rs` -/

theorem keccakF : Spec (Kraken.label! NativeRustcVmArm.Vm.KeccakF.entryLabel) KeccakFPre KeccakFPost :=
  keccakF_spec (placed_KeccakF hP) (memcpy hP)

theorem keccak256WordsHash :
    Spec (Kraken.label! NativeRustcVmArm.Vm.Keccak256WordsOfHashWords.entryLabel) Keccak256WordsHashPre
      Keccak256WordsHashPost :=
  NativeRustcVmArm.keccak256WordsHash_spec (placed_Keccak256WordsOfHashWords hP) (keccakF hP)

theorem hashPair : Spec (Kraken.label! NativeRustcVmArm.Vm.HashPair.entryLabel) HashPairPre HashPairPost :=
  NativeRustcVmArm.hashPair_spec (placed_HashPair hP) (keccak256WordsHash hP)

/-! ## `transcript.rs` -/

theorem duplexInput : ∀ sp, Spec (Kraken.label! NativeRustcVmArm.Vm.SpongeWDuplexInput.entryLabel)
    (DuplexInputPre sp) (DuplexInputPost sp) :=
  Transcript.DuplexInput.duplexInput_spec (placed_SpongeWDuplexInput hP)

theorem duplex :
    ∀ sp, Spec (Kraken.label! NativeRustcVmArm.Vm.SpongeWDuplex.entryLabel) (DuplexPre sp) (DuplexPost sp) :=
  Transcript.Duplex.duplex_spec (placed_SpongeWDuplex hP) (duplexInput hP) (keccakF hP)

theorem absorb :
    ∀ sp x, Spec (Kraken.label! NativeRustcVmArm.Vm.SpongeWAbsorb.entryLabel) (AbsorbPre sp x) (AbsorbPost sp x) :=
  Transcript.Absorb.absorb_spec (placed_SpongeWAbsorb hP) (duplex hP)

theorem squeeze :
    ∀ sp, Spec (Kraken.label! NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp) :=
  Transcript.Squeeze.squeeze_spec (placed_SpongeWSqueeze hP) (duplex hP)

theorem absorbNonce : ∀ sp x, Spec (Kraken.label! NativeRustcVmArm.Vm.SpongeWAbsorbNonce.entryLabel)
    (AbsorbNoncePre sp x) (AbsorbNoncePost sp x) :=
  Transcript.AbsorbNonce.absorbNonce_spec (placed_SpongeWAbsorbNonce hP) (absorb hP) (duplex hP)

theorem nextScalar : ∀ a s, Spec (Kraken.label! NativeRustcVmArm.Vm.TStateNextScalar.entryLabel)
    (NextScalarPre a s) (NextScalarPost a s) :=
  Transcript.NextScalar.nextScalar_spec (placed_TStateNextScalar hP)

theorem readScalar : ∀ a s, Spec (Kraken.label! NativeRustcVmArm.Vm.TStateReadScalar.entryLabel)
    (ReadScalarPre a s) (ReadScalarPost a s) :=
  Transcript.ReadScalar.readScalar_spec (placed_TStateReadScalar hP) (nextScalar hP) (absorb hP)

theorem readScalars : ∀ a s, Spec (Kraken.label! NativeRustcVmArm.Vm.TStateReadScalars.entryLabel)
    (ReadScalarsPre a s) (ReadScalarsPost a s) :=
  Transcript.ReadScalars.readScalars_spec (placed_TStateReadScalars hP) (readScalar hP)

theorem sampleChallenges : ∀ a s, Spec (Kraken.label! NativeRustcVmArm.Vm.TStateSampleChallenges.entryLabel)
    (SampleChallengesPre a s) (SampleChallengesPost a s) :=
  Transcript.SampleChallenges.sampleChallenges_spec (placed_TStateSampleChallenges hP)
    (squeeze hP)

theorem grind :
    ∀ a s, Spec (Kraken.label! NativeRustcVmArm.Vm.TStateGrind.entryLabel) (GrindPre a s) (GrindPost a s) :=
  Transcript.Grind.grind_spec (placed_TStateGrind hP) (nextScalar hP) (absorbNonce hP)

theorem readDigest : ∀ a s, Spec (Kraken.label! NativeRustcVmArm.Vm.TStateReadDigest.entryLabel)
    (ReadDigestPre a s) (ReadDigestPost a s) :=
  Transcript.ReadDigest.readDigest_spec (placed_TStateReadDigest hP) (absorb hP)

theorem readCommitment : ∀ a s, Spec (Kraken.label! NativeRustcVmArm.Vm.TStateReadCommitment.entryLabel)
    (ReadCommitmentPre a s) (ReadCommitmentPost a s) :=
  Transcript.ReadCommitment.readCommitment_spec (placed_TStateReadCommitment hP) (readDigest hP)

theorem backDigest : ∀ a s, Spec (Kraken.label! NativeRustcVmArm.Vm.TStateBackDigest.entryLabel)
    (BackDigestPre a s) (BackDigestPost a s) :=
  Transcript.BackDigest.backDigest_spec (placed_TStateBackDigest hP)

/-! ## `program.rs` -/

end

end NativeRustcVmArm.Assembly

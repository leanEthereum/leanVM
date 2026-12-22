module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.CheckAHead
public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Challenge
public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back
public import Bridge.NativeRustcVmX64.Code.Vm.BufEW30Extend.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Dot.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EqKernel.Names
public import Bridge.NativeRustcVmX64.Code.Vm.LinearTranspose.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Memcpy.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SumcheckOfSumcheckPlain.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SumcheckOfVerifyLayer.Names
public import Bridge.NativeRustcVmX64.Code.Vm.VerifyLayer.Names

/-! The exact x86-64 Keccak layer: project and check the product, sample a cubic point, run both
sumchecks, check the factorized dot product, and transpose the next claim's weights. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model
open NativeRustcVmX64.Vm.VerifyLayer

public section

variable [Host] {k : Nat}

/-- The placed `verify_layer` follows the reference reduction, including all rejection paths. -/
theorem verifyLayer_spec (hp : Placed code k)
    (hms : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hrs : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.TStateReadScalars.entryLabel)
      (ReadScalarsPre a s) (ReadScalarsPost a s))
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hek : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hsum : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.SumE.entryLabel) SumEPre SumEPost)
    (hsq : ∀ sp, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel)
      (SqueezePre sp) (SqueezePost sp))
    (hsquare : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost)
    (hiw : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.InstanceWeights.entryLabel)
      InstanceWeightsPre InstanceWeightsPost)
    (hpe : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    (hsl : ∀ a s x pt, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.entryLabel)
      (SumcheckLayerPre a s x pt) (SumcheckLayerPost a s x pt))
    (hspl : ∀ a s x, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.SumcheckOfSumcheckPlain.entryLabel)
      (SumcheckPlainPre a s x) (SumcheckPlainPost a s x))
    (hdot : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Dot.entryLabel) DotPre DotPost)
    (hlt : ∀ ws, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.LinearTranspose.entryLabel)
      (LinearTransposePre ws) (LinearTransposePost ws))
    (hmemcpy : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hext : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.BufEW30Extend.entryLabel)
      (BufEWExtendPre 30) (BufEWExtendPost 30)) :
    ∀ a s c, Spec (Kraken.Labels.label! entryLabel) (VerifyLayerPre a s c) (VerifyLayerPost a s c) := by
  intro a s c m hpre
  rw [hp.label NativeRustcVmX64.Vm.VerifyLayer.entry_at]
  refine front hp hms (hrs a s) hpre fun p s1 d hr hProduct ↦ ?_
  refine checkAFromProduct hp hmul hek hsum hpre hr hProduct fun d1 hA hrun ↦ ?_
  refine samplePoint hp hpre hsq hsquare hmul hA.body s1 hA.ts hA.args
    fun d2 hf ht hch hbx hbp h12 h13 hsA hsP ↦ ?_
  let ch := keccakLayerPoint (sqS s1).1
  let s2 := (sqS s1).2
  refine instanceKappa hp hpre hiw hsum hf s2 ch ht hch hbx
    fun d3 hf' ht' hmu hkap hch' hreg hsA' hsP' ↦ ?_
  have keepA := hsA.trans hsA'
  have keepP := hsP.trans hsP'
  have hP := keepP.ews hA.prod (by rw [Array.length_toList, hA.psize]; decide +kernel)
  have hCount := (keepA.sub (o' := 120) (n' := 8) (by decide) (by decide)).word hA.pointCount (by decide)
  refine evaluateProduct hp hpre hms hpe hf' s2 p ch ht'
    (hA.args.keep keepA (by decide) (by decide)) hP hA.psize hmu hkap hch'
    ((hreg .rbx rfl).trans hbx) ((hreg .rbp rfl).trans hbp)
    ((hreg .r13 rfl).trans (h13.trans hA.pointPtr))
    ((hreg .r12 rfl).trans (h12.trans hA.pointLen)) hCount fun d4 hB ↦ ?_
  exact back_run hp hms hmemcpy hdot hmul hek hlt hext hsq hspl hsl hrs hpre hB hrun

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer

/-- info: 'NativeRustcVmX64.KeccakGkr.VerifyLayer.verifyLayer_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.KeccakGkr.VerifyLayer.verifyLayer_spec

module

public import NativeRustcVmArm.KeccakGkr.VerifyLayer.Product
public import NativeRustcVmArm.KeccakGkr.VerifyLayer.Iota
public import NativeRustcVmArm.KeccakGkr.VerifyLayer.LocalHandoff

/-! The exact ARM verifier layer: projection and ι, the cubic challenge and
sumchecks, then the checked factorized reduction and the next claim. -/

namespace NativeRustcVmArm.KeccakGkr.VerifyLayer

open NativeRustcArm NativeVm.Model
open NativeRustcVmArm.Vm.VerifyLayer

public section

variable [NativeRustcArm.Host] {k : Nat}

/-- The native layer returns the modeled claim and transcript, or rejects. -/
theorem verifyLayer_spec (hp : Placed code k)
    (hz : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hr : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalars.entryLabel)
      (ReadScalarsPre a s) (ReadScalarsPost a s))
    (hm : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (he : Spec (Labels.label NativeRustcVmArm.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hs : Spec (Labels.label NativeRustcVmArm.Vm.SumE.entryLabel) SumEPre SumEPost)
    (hq : ∀ sp, Spec (Labels.label NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hsq : Spec (Labels.label NativeRustcVmArm.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost)
    (hi : Spec (Labels.label NativeRustcVmArm.Vm.InstanceWeights.entryLabel) InstanceWeightsPre InstanceWeightsPost)
    (hpv : Spec (Labels.label NativeRustcVmArm.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    (hse : ∀ a s v pt, Spec (Labels.label NativeRustcVmArm.Vm.SumcheckOfVerifyLayer.entryLabel)
      (SumcheckLayerPre a s v pt) (SumcheckLayerPost a s v pt))
    (hsp : ∀ a s v, Spec (Labels.label NativeRustcVmArm.Vm.SumcheckOfSumcheckPlain.entryLabel)
      (SumcheckPlainPre a s v) (SumcheckPlainPost a s v))
    (hd : Spec (Labels.label NativeRustcVmArm.Vm.Dot.entryLabel) DotPre DotPost)
    (ht : ∀ ws, Spec (Labels.label NativeRustcVmArm.Vm.LinearTranspose.entryLabel)
      (LinearTransposePre ws) (LinearTransposePost ws))
    (hc : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hx : Spec (Labels.label NativeRustcVmArm.Vm.BufEW30Extend.entryLabel)
      (BufEWExtendPre 30) (BufEWExtendPost 30)) :
    ∀ a s c, Spec (Labels.label NativeRustcVmArm.Vm.VerifyLayer.entryLabel) (VerifyLayerPre a s c)
      (VerifyLayerPost a s c) := by
  intro a s c m0 h
  have hl : Labels.label entryLabel = Host.addrOf (k + b0Offset) :=
    hp.label (j := entryOffset) entry_at
  rw [hl]
  refine entry_run hp h hz (hr a s) fun st p s₁ hpc hin hread ↦ ?_
  refine product_run hp h hm hpc hin hread fun st' hpc' hprod ↦ ?_
  have hiota : AtIota m0 a c p s₁ st'.data :=
    ⟨hprod.frame, hprod.inputs, hprod.ts, hprod.product, hprod.proj0, hprod.proj1, hprod.proj2,
      hprod.muSize, hprod.t, hprod.step, hprod.scratch, hprod.log, hprod.claim, hprod.mu, hprod.muHdr⟩
  refine iota_run hp h hz he hm hs hpc' hiota hread fun st'' hpc'' hj hrun ↦ ?_
  refine challenge_to_local hp h hz hm hs hq hsq hi hpv (fun t v ↦ hse a t v c.point)
    (hsp a) (hr a) hpc'' hj.frame hj.inputs (NativeRustcVm.Sumcheck.readScalars_size hread)
    hj.product hj.ts hrun hj.weights hj.pointSize hj.point hj.muDest hj.t hj.scratch hj.running hj.claim
    fun _ _ _ _ _ _ hpc₃ hloc hmodel ↦ ?_
  refine local_check_run hp h he hd hm hpc₃ hloc hmodel fun _ hred hrest ↦ ?_
  exact reduction_run hp h hq hm ht hc hx hred hrest

end

end NativeRustcVmArm.KeccakGkr.VerifyLayer

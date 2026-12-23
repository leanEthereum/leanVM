module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.Dot
public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.FactorsRun
public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.Beta
public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.Weights
public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.Tail

/-! After the first check and cubic-point sample, run both sumchecks, check the last equality,
sample the batching challenge directly, and write the transposed weights and new claim. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeVm.Model NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVm (WordAt)

public section

variable [Host] {k : Nat} {m : MachineData} {a : NativeRustcVm.Region} {s ss : TState}
  {c : KeccakClaimW} {p : Array EW} {ch : EW} {d : MachineData}

/-- The placed layer after the cubic point and initial sumcheck claim have been prepared. -/
theorem back_run (hp : Placed code k)
    (hms : Spec (Labels.label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hmemcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hdot : Spec (Labels.label NativeRustcVmX64.Vm.Dot.entryLabel) DotPre DotPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hek : Spec (Labels.label NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hlt : ∀ ws, Spec (Labels.label NativeRustcVmX64.Vm.LinearTranspose.entryLabel)
      (LinearTransposePre ws) (LinearTransposePost ws))
    (hext : Spec (Labels.label NativeRustcVmX64.Vm.BufEW30Extend.entryLabel)
      (BufEWExtendPre 30) (BufEWExtendPost 30))
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel)
      (SqueezePre sp) (SqueezePost sp))
    (hspl : ∀ a s x, Spec (Labels.label NativeRustcVmX64.Vm.SumcheckOfSumcheckPlain.entryLabel)
      (SumcheckPlainPre a s x) (SumcheckPlainPost a s x))
    (hsl : ∀ a s x pt, Spec (Labels.label NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.entryLabel)
      (SumcheckLayerPre a s x pt) (SumcheckLayerPost a s x pt))
    (hrs : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateReadScalars.entryLabel)
      (ReadScalarsPre a s) (ReadScalarsPost a s))
    (hpre : VerifyLayerPre a s c m) (h : BeforeLayer m a c p ch ss d)
    (hrun : runL s c m = rest3 c p ch ss) :
    Eventually (step1 Host.exe) (Goal a s c m) ⟨d, Host.addrOf (k + b42Offset)⟩ := by
  refine layer hp hpre (hsl a) h hrun fun pt v s' d' h3 hr3 ↦ ?_
  refine init_plain hp hpre hms h3 fun _ hi ↦ ?_
  refine run_plain hp hpre (hspl a) hi hr3 fun lp w s'' d'' ho hr4 ↦ ?_
  refine read_three hp hpre (hrs a) ho hr4 fun t s''' du h4 hr5 ↦ ?_
  refine factors hp hpre hms hek h4 fun _ hf ↦ ?_
  refine dot_run hp hpre hdot hmul hf fun _ hD ↦ ?_
  refine check hp hpre hmul hD hr5 fun _ h5 hr6 ↦ ?_
  refine beta hp hpre hsq h5 hr6 fun b s6 dl h6 hr7 ↦ ?_
  refine weights_run hp hpre hmul h6.body h6.lsz h6.beta h6.lanes h6.slices h6.live.args.scratch
    h6.slicePtr h6.tape fun df hb hw hpw ht hf ↦ ?_
  have keepW {o : Nat} {w : UInt64} (h1 : 112 ≤ o) (h2 : o + 8 ≤ 3928)
      (h3 : o + 8 ≤ 136 ∨ 144 ≤ o) (hw : WordAt dl.dmem (backLoc m o) w) :
      WordAt df.dmem (backLoc m o) w := (hf o 8 h1 h2 h3).word hw (by native_decide)
  have hb' : Body m (outs m) 8 df := ⟨hb.fr, NativeRustcVm.SameOutside.mono hb.same fun q hq ↦
    hq.elim .inl (fun hq ↦ .inr (weights_outs (geo_of hpre) q hq))⟩
  refine tail hp hpre hmul hlt hmemcpy hext h6.live.cap hr7 {
    body := hb'
    tape := ht
    chi := hw
    chiPtr := hpw
    scratch := keepW (by native_decide) (by native_decide) (by native_decide) h6.live.args.scratch
    claim := keepW (by native_decide) (by native_decide) (by native_decide) h6.live.args.claim
    weights := keepW (by native_decide) (by native_decide) (by native_decide) h6.live.args.weights
    point := keepW (by native_decide) (by native_decide) (by native_decide) h6.live.args.point
    muPtr := keepW (by native_decide) (by native_decide) (by native_decide) h6.live.args.mu
    pointCount := by rw [h6.live.psz]; exact keepW (by native_decide) (by native_decide) (by native_decide) h6.live.pointCount
    mu := (hf 2352 392 (by native_decide) (by native_decide) (by native_decide)).buf h6.live.mu
    pt := (hf 1368 720 (by native_decide) (by native_decide) (by native_decide)).ews h6.live.point (by
      simpa using Nat.mul_le_mul_left 24 h6.live.cap)
    beta := (hf 552 24 (by native_decide) (by native_decide) (by native_decide)).ew h6.beta
    t0Lo := keepW (by native_decide) (by native_decide) (by native_decide) h6.t0Lo
    t0Mid := keepW (by native_decide) (by native_decide) (by native_decide) h6.t0Mid
    t0Hi := keepW (by native_decide) (by native_decide) (by native_decide) h6.t0Hi
    t1Lo := keepW (by native_decide) (by native_decide) (by native_decide) h6.t1Lo
    t1Mid := keepW (by native_decide) (by native_decide) (by native_decide) h6.t1Mid
    t1Hi := keepW (by native_decide) (by native_decide) (by native_decide) h6.t1Hi
    t2 := (hf 264 24 (by native_decide) (by native_decide) (by native_decide)).ew h6.t2 }

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer

module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontV6
public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.LayersAll
public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.Back.Combined

/-! Compose the word batching, first claim, twelve layers and combined opening of `verify_keccak`. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak

open NativeRustcX64 NativeVm.Model NativeRustcVmX64.Vm.VerifyKeccak

public section

variable [Host] {k : Nat}

/-- `verify_keccak`'s verdict and caller frame. -/
theorem verifyKeccak_spec (hp : Placed code k)
    (hsc : V6.SampleSpec) (heq : V6.KernelSpec) (hdot : V6.DotSpec)
    (hbl : Spec (Labels.label NativeRustcVmX64.Vm.BitLength.entryLabel) BitLengthPre BitLengthPost)
    (hgr : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateGrind.entryLabel) (GrindPre a s) (GrindPost a s))
    (hrs : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateReadScalar.entryLabel)
      (ReadScalarPre a s) (ReadScalarPost a s))
    (hfc : ∀ inst seg ow, Spec (Labels.label NativeRustcVmX64.Vm.FirstClaim.entryLabel)
      (FirstClaimPre inst seg ow) (FirstClaimPost inst seg ow))
    (hcp : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hvl : ∀ a s c, Spec (Labels.label NativeRustcVmX64.Vm.VerifyLayer.entryLabel)
      (VerifyLayerPre a s c) (VerifyLayerPost a s c))
    (hko : ∀ a s inst first claim iw, Spec (Labels.label NativeRustcVmX64.Vm.KeccakOpen.entryLabel)
      (KeccakOpenPre a s inst first claim iw) (KeccakOpenPost a s inst first claim iw)) :
    ∀ a s inst values, Spec (Labels.label entryLabel)
      (VerifyKeccakPre a s inst values) (VerifyKeccakPost a s inst values) := by
  intro a s inst values m hpre
  refine V6.frontToLayer hp hpre hsc heq hdot hbl (hgr a) (hrs a) hfc hcp
    fun _ _ _ _ _ hentry hfirst hmod ↦ ?_
  exact V6.layersStep hp hpre (hvl a) hentry hfirst hmod fun _ _ _ hcarry hmod' ↦
    V6.combined hp hpre (fun tr ↦ hko a tr inst) hcarry hfirst hmod'

end

end NativeRustcVmX64.KeccakGkr.VerifyKeccak

/-- info: 'NativeRustcVmX64.KeccakGkr.VerifyKeccak.verifyKeccak_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.KeccakGkr.VerifyKeccak.verifyKeccak_spec

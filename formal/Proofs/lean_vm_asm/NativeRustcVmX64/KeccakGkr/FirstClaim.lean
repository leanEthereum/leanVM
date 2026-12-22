module

public import NativeRustcVmX64.KeccakGkr.FirstClaim.Last
public import NativeRustcVmX64.KeccakGkr.FirstClaim.Result
public import Bridge.NativeRustcVmX64.Code.Vm.BufEW30Extend.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EqKernel.Names
public import Bridge.NativeRustcVmX64.Code.Vm.FirstClaim.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Kmul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Memcpy.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Memset.Names

/-!
# `first_claim` meets its contract (x86-64)

The verifier clears the bit weights, folds the output words' windows into them, then builds
the instance kernel and claim point and writes the result.
-/

namespace NativeRustcVmX64.KeccakGkr.FirstClaim

open NativeRustcX64 NativeVm.Model NativeRustcVmX64.Vm.FirstClaim

public section

variable [Host] {k : Nat}

/-- The pinned `first_claim` computes the first claim from the word weights and output value. -/
theorem firstClaim_spec (hp : Placed code k)
    (heq : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hext : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.BufEW30Extend.entryLabel) (BufEWExtendPre 30) (BufEWExtendPost 30))
    (hmemcpy : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hkmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Kmul.entryLabel) KmulPre KmulPost)
    (hmemset : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (inst segment outputWeights : Array EW) :
    Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.FirstClaim.entryLabel) (FirstClaimPre inst segment outputWeights)
      (FirstClaimPost inst segment outputWeights) := by
  intro m0 hpre
  have hl : Kraken.Labels.label! NativeRustcVmX64.Vm.FirstClaim.entryLabel = Host.addrOf (k + NativeRustcVmX64.Vm.FirstClaim.b0Offset) := label_of_infix hp b0_in_code rfl
  rw [hl]
  exact (initialize_weights hp hpre).bind fun _ ⟨hpc, hI⟩ ↦
    (output_weight_loop hp hpre hkmul hpc hI).bind fun _ ⟨hpc, hI⟩ ↦
    finish_chain hp hpre heq hmul hext hmemcpy hmemset hpc hI

end

end NativeRustcVmX64.KeccakGkr.FirstClaim

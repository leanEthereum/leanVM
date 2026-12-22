module

public import Bridge.NativeRustcVmArm.Code.Vm.BufEW30Extend.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EqKernel.Names
public import Bridge.NativeRustcVmArm.Code.Vm.FirstClaim.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Kmul.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Memcpy.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Memset.Names
public import NativeRustcVmArm.KeccakGkr.FirstClaim.Loop
public import NativeRustcVmArm.KeccakGkr.FirstClaim.Result

/-!
# `first_claim` meets its contract

The prologue zeros the output bit weights (`prologue`). The window loops add the batched
output words' weights (`w_loop`). The final blocks build the instance kernel and point
(`mid`, `tail`), compute the value and return the claim (`finish`).
-/

namespace NativeRustcVmArm.KeccakGkr.FirstClaim

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model
open NativeRustcVmArm.Vm.FirstClaim NativeRustcVmArm.Arrays NativeRustcVmArm.Sumcheck

public section

variable [NativeRustcArm.Host] {k : Nat}

/-- The native first claim computes all bit weights, both claim buffers, and the cubic value. -/
theorem firstClaim_spec (hp : Placed code k)
    (heq : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hext : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.BufEW30Extend.entryLabel) (BufEWExtendPre 30) (BufEWExtendPost 30))
    (hmemcpy : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hkmul : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Kmul.entryLabel) KmulPre KmulPost)
    (hmemset : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (inst segment output : Array EW) :
    Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.FirstClaim.entryLabel) (FirstClaimPre inst segment output)
      (FirstClaimPost inst segment output) := by
  intro m0 hpre
  have hl : Kraken.Labels.label! NativeRustcVmArm.Vm.FirstClaim.entryLabel = Host.addrOf (k + NativeRustcVmArm.Vm.FirstClaim.b0Offset) := hp.label (j := NativeRustcVmArm.Vm.FirstClaim.entryOffset) NativeRustcVmArm.Vm.FirstClaim.entry_at
  rw [hl]
  refine (prologue hp hpre).bind fun _ ⟨hpc, hI⟩ ↦ ?_
  refine (w_loop hp hpre hkmul 0 (by decide) (by simpa using hpc) hI).bind
    fun st ⟨hpc, hb, ha, hw⟩ ↦ ?_
  have hw' : ElemsAt st.data.dmem (firstWeights m0) ((keccakOutputWeights output).getD · 0) 1600 := by
    rw [NativeVm.Math.Keccak.keccakOutputWeights_wordsPrefix]
    exact hw
  exact (mid hp hpre heq hmemset hpc ⟨hb, ha, hw'⟩).bind fun _ ⟨hpc, hI⟩ ↦
    (tail hp hpre hext hmemset hpc hI).bind fun _ ⟨hpc, hI⟩ ↦ finish hp hpre hmul hmemcpy hpc hI

end

end NativeRustcVmArm.KeccakGkr.FirstClaim

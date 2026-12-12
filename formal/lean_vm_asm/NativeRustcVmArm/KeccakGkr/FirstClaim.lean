module

public import NativeRustcVmArm.Code.Vm.BufEW30Extend.Names
public import NativeRustcVmArm.Code.Vm.EWMul.Names
public import NativeRustcVmArm.Code.Vm.EqKernel.Names
public import NativeRustcVmArm.Code.Vm.FirstClaim.Names
public import NativeRustcVmArm.Code.Vm.Memcpy.Names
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

/-- **`first_claim` meets its contract**, given `eq_kernel`'s, `EW::mul`'s,
`Buf<EW, 30>::extend`'s and `memcpy`'s. -/
theorem firstClaim_spec (hp : Placed code k)
    (heq : Spec (Labels.label NativeRustcVmArm.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hext : Spec (Labels.label NativeRustcVmArm.Vm.BufEW30Extend.entryLabel) (BufEWExtendPre 30) (BufEWExtendPost 30))
    (hmemcpy : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (inst segment output : Array EW) :
    Spec (Labels.label NativeRustcVmArm.Vm.FirstClaim.entryLabel) (FirstClaimPre inst segment output)
      (FirstClaimPost inst segment output) := by
  intro m0 hpre
  have hl : Labels.label NativeRustcVmArm.Vm.FirstClaim.entryLabel = Host.addrOf (k + NativeRustcVmArm.Vm.FirstClaim.b0Offset) := hp.label (j := NativeRustcVmArm.Vm.FirstClaim.entryOffset) NativeRustcVmArm.Vm.FirstClaim.entry_at
  rw [hl]
  refine (prologue hp hpre).bind fun _ ⟨hpc, hI⟩ ↦ ?_
  refine (w_loop hp hpre hmul 0 (by decide) (by simpa using hpc) hI).bind
    fun _ ⟨hpc, hb, ha, hw⟩ ↦ ?_
  exact (mid hp hpre heq hpc hb ha hw).bind fun _ ⟨hpc, hI⟩ ↦
    (tail hp hpre hext hpc hI).bind fun _ ⟨hpc, hI⟩ ↦ finish hp hpre hmul hmemcpy hpc hI

end

end NativeRustcVmArm.KeccakGkr.FirstClaim

module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Entry2
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Rows
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Check

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeVm.Model NativeRustcVmArm.Vm.KeccakOpen
open LeanVM.Protocol.Verifier

public section

/-- `keccak_open` batches the three claims, runs the sumcheck, and checks its terminal value. -/
theorem keccakOpen_spec [Host] {k : Nat} (hp : Placed code k)
    (hbl : Spec (label NativeRustcVmArm.Vm.BitLength.entryLabel) BitLengthPre BitLengthPost)
    (hgr : ∀ a s, Spec (label NativeRustcVmArm.Vm.TStateGrind.entryLabel) (GrindPre a s) (GrindPost a s))
    (hsq : ∀ sp, Spec (label NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hmul : Spec (label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hsc : ∀ a s, Spec (label NativeRustcVmArm.Vm.SumcheckOfSumcheckPlain.entryLabel)
      (SumcheckPlainPre a s) (SumcheckPlainPost a s))
    (hrs : ∀ a s, Spec (label NativeRustcVmArm.Vm.TStateReadScalars.entryLabel)
      (ReadScalarsPre a s) (ReadScalarsPost a s))
    (hek : Spec (label NativeRustcVmArm.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hsw : ∀ segment weights slots, Spec (label NativeRustcVmArm.Vm.SlotWeights.entryLabel)
      (SlotWeightsPre segment weights slots) (SlotWeightsPost segment weights slots))
    (hmle : Check.MleSpec) (heval : Check.EqSpec) (hdot : Check.DotSpec) :
    ∀ a s inst first claim iw, Spec (label entryLabel) (KeccakOpenPre a s inst first claim iw)
      (KeccakOpenPost a s inst first claim iw) := by
  intro a s inst first claim iw m0 h
  rw [show label entryLabel = Host.addrOf (k + b0Offset) from hp.label (j := entryOffset) entry_at]
  refine grind_run hp h hbl hgr fun st t hpc hb hregs hg ht ↦ ?_
  refine (batch_run hp h hsq hmul hpc hb hregs ht).bind fun _ ⟨hpc, hb⟩ ↦ ?_
  refine (sum_run hp h hsc hpc hb).bind fun _ ⟨hpc, hb⟩ ↦ ?_
  refine slices_run hp h hrs hpc hb (by rw [runOpen_eq, hg, Option.bind_some])
    fun st t' p sl value hpc hr hrun ↦ ?_
  refine (rows_run hp h hek hsw hpc hr).bind fun _ ⟨hpc, hw⟩ ↦ ?_
  have hn : inst.size = m0.regs.X2.toNat := h.2.2.2.2.1
  have hslots : (slotKernel inst.size p).size = 64 := by
    rw [slotKernel, NativeVm.Math.Keccak.eqKernel_size, Array.size_extract, Nat.min_self,
      hr.pointSize, ← hn, Nat.add_sub_cancel_left]
    rfl
  refine (windows_run hp h hmul hslots (NativeVm.Math.Keccak.slotRow_size ..)
    (NativeVm.Math.Keccak.slotRow_size ..) hpc hw).bind
    fun _ ⟨hpc, hb, hd, hx19, hx22, hx24, hi, hc⟩ ↦ ?_
  exact check_run hp h hmul hmle heval hdot hpc hb hd hx19 hx22 hx24 hi hc hrun

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen

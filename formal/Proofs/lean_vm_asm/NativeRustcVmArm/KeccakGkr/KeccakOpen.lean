module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Entry2
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Rows
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Check

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeVm.Model NativeRustcVmArm.Vm.KeccakOpen

public section

/-- The opening batches the three claims, constructs both slice rows, and checks the sumcheck's terminal value. -/
theorem keccakOpen_spec [Host] {k : Nat} (hp : Placed code k)
    (hsq : ∀ sp, Spec (Kraken.label! NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hmul : Windows.MulSpec) (hkmul : Windows.KmulSpec) (hsc : SumSpec) (hrs : ReadSpec)
    (hek : Spec (Kraken.label! NativeRustcVmArm.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hsw : ∀ segment weights slots, Spec (Kraken.label! NativeRustcVmArm.Vm.SlotWeights.entryLabel)
      (SlotWeightsPre segment weights slots) (SlotWeightsPost segment weights slots))
    (hmle : Check.MleSpec) (heval : Check.EqSpec) (hdot : Check.DotSpec) :
    ∀ a s inst first claim iw, Spec (Kraken.label! entryLabel) (KeccakOpenPre a s inst first claim iw)
      (KeccakOpenPost a s inst first claim iw) := by
  intro a s inst first claim iw m0 h
  rw [show Kraken.label! entryLabel = Host.addrOf (k + b0Offset) from hp.label (j := entryOffset) entry_at]
  refine (squeeze_run hp h hsq).bind fun _ ⟨pc, A⟩ ↦ ?_
  refine (input_product hp h hmul pc A).bind fun _ ⟨pc, B⟩ ↦ ?_
  refine (batch_run hp h hmul pc B).bind fun _ ⟨pc, C⟩ ↦ ?_
  refine (sum_run hp h hsc pc C).bind fun _ ⟨pc, D⟩ ↦ ?_
  refine slices_run hp h hrs pc D fun st t p sl value pc rd hrun ↦ ?_
  have P : RowStart a m0 t p sl (challenge s) value st.data :=
    ⟨rd.body, rd.out, rd.ts, rd.pointSize, rd.words.instPtr, rd.words.claimPtr, rd.words.firstPtr,
      rd.words.gammaAt, rd.x19, rd.x20, rd.x21, rd.x22, rd.x23, rd.x25, congrArg UInt64.toBitVec rd.x29⟩
  refine (rows_run hp h hek hsw pc P).bind fun _ ⟨pc, W⟩ ↦ ?_
  have hn : inst.size = m0.regs.X2.toNat := h.2.2.2.2.1
  have hslots : (slotKernel inst.size p).size = 64 := by
    rw [slotKernel, NativeVm.Math.Keccak.eqKernel_size, Array.size_extract, Nat.min_self,
      rd.pointSize, ← hn, Nat.add_sub_cancel_left]
    rfl
  refine (Windows.windows_run hp h hmul hkmul hslots (NativeVm.Math.Keccak.slotRow_size ..)
    (NativeVm.Math.Keccak.slotRow_size ..) pc W).bind
    fun _ ⟨pc, F, R, hrow⟩ ↦ ?_
  exact check_run hp h hmul hmle heval hdot pc F.body ⟨F.data.ts, F.data.out, F.data.pointSize⟩
    R F.inputRow hrow hrun

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen

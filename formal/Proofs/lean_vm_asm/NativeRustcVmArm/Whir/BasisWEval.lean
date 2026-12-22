module

public import Bridge.NativeRustcVmArm.Code.Vm.BasisWEval.Names
public import Bridge.NativeRustcVmArm.Code.Vm.ColumnWeight.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EqEval.Names
public import Bridge.NativeRustcVmArm.Code.Vm.LayoutWPlacement.Names
public import Bridge.NativeRustcVmArm.Code.Vm.RingClaimWeight.Names
public import NativeRustcVmArm.Whir.BasisWEval.Tail

/-! The exact v8 ARM basis evaluation: a scaled ring term, placed columns, and the OOD term. -/

namespace NativeRustcVmArm.Whir.BasisWEval

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model
open NativeRustcVm.Whir NativeRustcVmArm.Vm.BasisWEval

public section

variable [Host] {k : Nat}

/-- **`BasisW::eval`'s contract.** -/
theorem basisWEval_spec (hp : Placed code k)
    (hpl : ∀ L, Spec (Kraken.label! NativeRustcVmArm.Vm.LayoutWPlacement.entryLabel) (LayoutWPlacementPre L)
      (LayoutWPlacementPost L))
    (hrcw : Spec (Kraken.label! NativeRustcVmArm.Vm.RingClaimWeight.entryLabel) RingClaimWeightPre RingClaimWeightPost)
    (hcw : Spec (Kraken.label! NativeRustcVmArm.Vm.ColumnWeight.entryLabel) ColumnWeightPre ColumnWeightPost)
    (heq : Spec (Kraken.label! NativeRustcVmArm.Vm.EqEval.entryLabel) EqEvalPre EqEvalPost)
    (hmul : Spec (Kraken.label! NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost) (ba : BasisAddrs) (b : BasisW) :
    Spec (Kraken.label! NativeRustcVmArm.Vm.BasisWEval.entryLabel) (BasisWEvalPre ba b) (BasisWEvalPost b) := by
  intro m0 hpre
  obtain ⟨v, h⟩ := in_of_pre hpre
  rw [show Kraken.Labels.label! NativeRustcVmArm.Vm.BasisWEval.entryLabel = Host.addrOf (k + NativeRustcVmArm.Vm.BasisWEval.b0Offset) from hp.label (j := NativeRustcVmArm.Vm.BasisWEval.entryOffset) NativeRustcVmArm.Vm.BasisWEval.entry_at]
  have hend : ∀ st : MachineState, st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.BasisWEval.b21Offset) → End m0 ba b v st.data →
      Eventually (step1 Host.exe) (fun s ↦ s.pc = retOf m0 ∧ BasisWEvalPost b m0 s.data) st :=
    fun st hpc he ↦ finish hp h heq hmul hpc he
  exact entry hp h hpl fun st hpc ha ↦ ring_call hp h hrcw hpc ha fun st' hpc' hw hf hs hcs ↦
    first hp h hmul ha hpc' hw hf hs hcs
      (fun st'' hpc'' hl ↦ loop_run hp h hcw hmul hend rfl hpc'' hl) hend

end

end NativeRustcVmArm.Whir.BasisWEval

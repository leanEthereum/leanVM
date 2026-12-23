module

public import NativeRustcVmX64.Tables.TableWeights.Loop

namespace NativeRustcVmX64.Tables.TableWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TableWeights

public section

variable [Host] {k : Nat} {m : MachineData}

theorem turn (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hpre : TableWeightsPre m) {c : Nat} {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b10Offset)) (hI : It m c s.data) :
    Eventually (step1 Host.exe) (fun s' ↦
      (s'.pc = Host.addrOf (k + b10Offset) ∧ It m (c + 1) s'.data) ∨
      (s'.pc = Host.addrOf (k + b12Offset) ∧ Fin m s'.data)) s := by
  have ⟨hS, _, _, _, _, hPt, _⟩ := hpre
  refine Eventually.bind (head_step hp hpre hpc hI) fun t ⟨ht, hR⟩ ↦ ?_
  refine Eventually.bind (first_mul hp hmul hS hPt ht hR.it hR.hi hR.top hR.tall)
    fun s₁ ⟨hpc₁, h₁, hP₁⟩ ↦ ?_
  refine Eventually.bind (next_mul hp hmul hS (j := 1) (by native_decide) (by native_decide) hpc₁ h₁ hP₁)
    fun s₂ ⟨hpc₂, h₂, hP₂⟩ ↦ ?_
  refine Eventually.bind (next_mul hp hmul hS (j := 2) (by native_decide) (by native_decide) hpc₂ h₂ (hP₂ (by native_decide)))
    fun s₃ ⟨hpc₃, h₃, hP₃⟩ ↦ ?_
  refine Eventually.bind (next_mul hp hmul hS (j := 3) (by native_decide) (by native_decide) hpc₃ h₃ (hP₃ (by native_decide)))
    fun s₄ ⟨hpc₄, h₄, hP₄⟩ ↦ ?_
  refine Eventually.bind (next_mul hp hmul hS (j := 4) (by native_decide) (by native_decide) hpc₄ h₄ (hP₄ (by native_decide)))
    fun s₅ ⟨hpc₅, h₅, hP₅⟩ ↦ ?_
  exact Eventually.bind (next_mul hp hmul hS (j := 5) (by native_decide) (by native_decide) hpc₅ h₅ (hP₅ (by native_decide)))
    fun _ ⟨hpc₆, h₆, _⟩ ↦ finish_turn hp hpre hpc₆ h₆

end
end NativeRustcVmX64.Tables.TableWeights

module

public import NativeRustcVmX64.Whir.GlueLevel.Exit

namespace NativeRustcVmX64.Whir.GlueLevel

open NativeRustcX64 NativeVm.Model NativeRustcVm.Whir NativeRustcVmX64.Vm.GlueLevel

public section

variable [Host] {k : Nat}

set_option linter.concreteInstances false in
/-- Commit the pending point and queries with the batching scalar and suffix index,
advance the claim, and restore the caller's stack pointer and saved registers. -/
theorem glueLevel_spec (hp : Placed code k)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hsq : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost) :
    ∀ s p qs, Spec (Kraken.Labels.label! entryLabel) (GlueLevelPre s p qs) (GlueLevelPost s p qs) := by
  intro s p qs m0 hpre
  have c := Ctx.of_pre hpre
  rw [hp.label entry_at]
  refine Eventually.bind (head hp c) fun _ ⟨hpc,h⟩ ↦ ?_
  refine Eventually.bind (first hp hmul hpc c h) fun _ ⟨hpc,h⟩ ↦ ?_
  refine Eventually.bind (second hp hsq hpc c h) fun _ ⟨hpc,h⟩ ↦ ?_
  refine Eventually.bind (third hp hmul hpc c h) fun _ ⟨hpc,h⟩ ↦ ?_
  exact finish hp hpc c h

end
end NativeRustcVmX64.Whir.GlueLevel

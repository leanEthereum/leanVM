module

public import NativeRustcVmArm.Whir.GlueLevel.Exit

set_option linter.concreteInstances false

namespace NativeRustcVmArm.Whir.GlueLevel

open NativeRustcArm NativeVm.Model NativeRustcVmArm.Vm.GlueLevel

public section

variable [Host] {k : Nat}

/-- `glue_level` completes the new slot and adds both claims to the accumulator. -/
theorem glueLevel_spec (hp : Placed code k)
    (hmul : Spec (Kraken.label! NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hsq : Spec (Kraken.label! NativeRustcVmArm.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost)
    (s : WhirStateW) (p : Array EW) (qs : Array UInt64) :
    Spec (Kraken.label! NativeRustcVmArm.Vm.GlueLevel.entryLabel) (GlueLevelPre s p qs) (GlueLevelPost s p qs) := by
  intro m0 hpre
  rw [show Kraken.label! NativeRustcVmArm.Vm.GlueLevel.entryLabel = Host.addrOf (k + b0Offset) from
    hp.label NativeRustcVmArm.Vm.GlueLevel.entry_at]
  exact head_step hp hpre fun _ hpc hret hh ↦
    products_step hp hmul hsq hpre hpc hret hh fun _ h ↦ exit_step hp hpre hh h

end

end NativeRustcVmArm.Whir.GlueLevel

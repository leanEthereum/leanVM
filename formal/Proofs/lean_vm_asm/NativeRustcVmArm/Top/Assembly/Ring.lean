module

public import NativeRustcVmArm.Top.Assembly.Layout
public import NativeRustcVmArm.Ring.Psi
public import NativeRustcVmArm.Ring.Coeff
public import NativeRustcVmArm.Ring.Target
public import NativeRustcVmArm.Ring.Column
public import NativeRustcVmArm.Ring.Weight
public import NativeRustcVmArm.Ring.Claim
public import NativeRustcVmArm.Ring.Switch

/-!
# Ring switching, placed in `leanvm_verify`'s program

The ring-switching functions and the stack weights (`ring_psi`, `ring_coefficients`, `ring_target`,
`ring_switch`, `column_weight`, `ring_weight`, `ring_claim_weight`), instantiated at their places
in `Vm.code` with their callees' instantiated contracts.
-/

namespace NativeRustcVmArm.Assembly

open NativeRustcArm NativeRustcVmArm.Placement

public section

variable [NativeRustcArm.Host] (hP : VmAsm.Statement.Arm.AllPlaced)
include hP

theorem ringPsi : Spec (Kraken.label! NativeRustcVmArm.Vm.RingPsi.entryLabel) RingPsiPre RingPsiPost :=
  Ring.Psi.ringPsi_spec (placed_RingPsi hP) (ewMul hP) (ewSquare hP)

theorem ringCoefficients :
    Spec (Kraken.label! NativeRustcVmArm.Vm.RingCoefficients.entryLabel) RingCoefficientsPre RingCoefficientsPost :=
  Ring.Coeff.ringCoefficients_spec (placed_RingCoefficients hP) (memcpy hP) (ewMul hP)
    (ewSqIter hP)

theorem ringTarget : Spec (Kraken.label! NativeRustcVmArm.Vm.RingTarget.entryLabel) RingTargetPre RingTargetPost :=
  Ring.Target.ringTarget_spec (placed_RingTarget hP) (ringPsi hP) (ewSqIter hP)
    (polyEval hP) (ewMul hP)

theorem ringSwitch : ∀ a s,
    Spec (Kraken.label! NativeRustcVmArm.Vm.RingSwitch.entryLabel) (RingSwitchPre a s) (RingSwitchPost a s) :=
  Ring.Switch.ringSwitch_spec (placed_RingSwitch hP) (memset hP) (sampleChallenges hP)
    (ringCoefficients hP) (ringTarget hP)

theorem columnWeight : Spec (Kraken.label! NativeRustcVmArm.Vm.ColumnWeight.entryLabel) ColumnWeightPre ColumnWeightPost :=
  Ring.Column.columnWeight_spec (placed_ColumnWeight hP) (stackPoint hP) (eqEval hP)

theorem ringWeight : Spec (Kraken.label! NativeRustcVmArm.Vm.RingWeight.entryLabel) RingWeightPre RingWeightPost :=
  Ring.Weight.ringWeight_spec (placed_RingWeight hP) (ewMul hP) (ewSquare hP) (memset hP)

theorem ringClaimWeight :
    Spec (Kraken.label! NativeRustcVmArm.Vm.RingClaimWeight.entryLabel) RingClaimWeightPre RingClaimWeightPost :=
  Ring.Claim.ringClaimWeight_spec (placed_RingClaimWeight hP) (eqEvalFn hP) (ringWeight hP)
    (ewMul hP)

end

end NativeRustcVmArm.Assembly

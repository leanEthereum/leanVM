module

public import Bridge.NativeRustcVmArm.Code.Vm.EWSquare.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmArm.Code.Vm.RingWeight.Names
public import NativeRustcVmArm.Ring.Weight.Start
public import NativeRustcVmArm.Ring.Weight.Sum
public import NativeRustcVmArm.Ring.Weight.Zero

/-!
# `ring_weight`'s contract

The prologue clears the power buffer and branches on `|r|`. With `r` empty it sums the
coefficients; otherwise it copies `r` into the buffer. Each coefficient's turn multiplies
by the factors from the common prefix with `r'`, squares the powers, and adds the product
to the total. The epilogue stores `some` total.
-/

namespace NativeRustcVmArm.Ring.Weight

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Ring
open NativeRustcVmArm.Vm.RingWeight

set_option linter.concreteInstances false

public section

variable [Host] {k : Nat}

/-- **`ring_weight`'s contract.** -/
theorem ringWeight_spec (hp : Placed code k)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hsq : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost)
    (hms : MemsetSpec) :
    Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.RingWeight.entryLabel) RingWeightPre RingWeightPost := by
  intro m0 h
  rw [show Kraken.Labels.label! NativeRustcVmArm.Vm.RingWeight.entryLabel = Host.addrOf (k + NativeRustcVmArm.Vm.RingWeight.b0Offset) from hp.label (j := NativeRustcVmArm.Vm.RingWeight.entryOffset) NativeRustcVmArm.Vm.RingWeight.entry_at]
  exact stepEntry hp h hms fun m hb ↦ stepBranch hp hb
    (fun m hb hz ↦ stepSum hp h hb hz)
    (fun m hb hr ↦ stepCopy hp h hb hr
      (fun m hc hq ↦ stepEmptyRight hp h hsq hc hr hq)
      (fun m hc hq ↦ stepNonempty hp h hmul hsq hc hr hq))

end

end NativeRustcVmArm.Ring.Weight

module

public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import NativeRustcVmArm.Layout.Evaluate.Inner
public import NativeRustcVmArm.Layout.Evaluate.Outer

namespace NativeRustcVmArm.Layout.Evaluate

open NativeRustcArm NativeVm.Model NativeRustcVmArm.Vm.Evaluate

public section

variable [Host] {k : Nat}

/-- `evaluate` computes the form on its row and stores the cubic result at X0. -/
theorem evaluate_spec (hp : Placed code k)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost) {f : FormW} :
    Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Evaluate.entryLabel) (EvaluatePre f) (EvaluatePost f) :=
  evaluate_outer hp (fun hF hi ↦ inner_step hp hmul hF hi)

end

end NativeRustcVmArm.Layout.Evaluate

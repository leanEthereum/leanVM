module

public import NativeRustcVmArm.Program.Evaluate.Head
public import NativeRustcVmArm.Program.Evaluate.Loop

/-!
# `Program::evaluate` on AArch64

**`programEvaluate_spec`**: rustc's `Program::evaluate(&self, point, low, scaled)`, given the
contracts of `eq_kernel_scaled`, `eq_eval_fn`, `block_value` and `EW::mul`, stores at `out` the
model's `evaluate` of the program at the point (`NativeVm.Model.Program.evaluate`). `start5`
checks the input and writes the low weights; `loop` visits the blocks and checks the final cursor.
-/

namespace NativeRustcVmArm.Program.Evaluate

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Vm.ProgramEvaluate

public section

/-- **`Program::evaluate` meets its contract.** -/
theorem programEvaluate_spec [Host] {k : Nat} (hp : Placed code k)
    (hks : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.FieldEqKernelScaled.entryLabel)
      EqKernelScaledPre EqKernelScaledPost)
    (hef : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate.entryLabel)
      EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost)
    (hbv : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.ProgramBlockValue.entryLabel)
      ProgramBlockValuePre ProgramBlockValuePost)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    Spec (Kraken.Labels.label! entryLabel) ProgramEvaluatePre ProgramEvaluatePost := by
  intro m0 hpre
  have h := P.intro hpre
  rw [show Kraken.Labels.label! entryLabel = Host.addrOf (k + b0Offset) from hp.label entry_at]
  refine (start5 hp h hks).bind fun s hs ↦ ?_
  rcases hs with g | ⟨h64, hpc, hls, hr⟩
  · exact .done _ g
  exact loop hp h hef hbv hmul h64 _ 0 _ s rfl (Nat.two_pow_pos _) h.hdr hr hpc hls

end

end NativeRustcVmArm.Program.Evaluate

/--
info: 'NativeRustcVmArm.Program.Evaluate.programEvaluate_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NativeRustcVmArm.Program.Evaluate.programEvaluate_spec

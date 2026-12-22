module

public import NativeRustcVmArm.Whir.SampleQueries.Inner
public import NativeRustcVmArm.Whir.SampleQueries.Outer

/-! Inductions for the windows of a challenge and the challenges of a sampler run. -/

namespace NativeRustcVmArm.Whir.SampleQueries

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.SampleQueries
open NativeRustcVm NativeRustcVm.Transcript NativeRustcVm.Whir NativeVm.Model

public section

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {m : MachineData} {k : Nat}

private theorem innerRun (hp : Placed code k) (h : SampleQueriesPre a s0 m)
    (hqb : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.QueryBits.entryLabel) QueryBitsPre QueryBitsPost)
    {j r n : Nat} {s : TState} {qs : List UInt64} (i : Nat) (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + b10Offset)) (hi : Inner a s0 m j r s qs n i st.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b5Offset) ∧
      Advance a s0 m j r n (sq s).2 (qs ++ (chunk (dep m) (sq s).1 n).toList) u.data) st := by
  refine Eventually.bind (inner_step hp h hqb hpc hi) fun u hu ↦ ?_
  rcases hu with ⟨hpc', hi'⟩ | he
  · have := hi.ilt
    exact innerRun hp h hqb (i + 1) u hpc' hi'
  · exact .done _ he
termination_by n - i
decreasing_by omega

/-- The outer loop terminates even when depth gives zero windows: the fuel still decreases. -/
theorem outerRun (hp : Placed code k) (h : SampleQueriesPre a s0 m)
    (hsq : ∀ sp, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hqb : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.QueryBits.entryLabel) QueryBitsPre QueryBitsPost)
    (j : Nat) {r : Nat} {s : TState} {qs : List UInt64} (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + b6Offset)) (ho : Outer a s0 m j r s qs st.data) :
    Eventually (step1 Host.exe) (Goal a s0 m) st := by
  have := ho.jlt
  refine Eventually.bind (outerStep hp h hsq hpc ho) fun u hu ↦ ?_
  rcases hu with he | ⟨hp', ha⟩ | ⟨hp', hi⟩
  · exact .done _ he
  · exact advance hp h hp' ha (fun _ x ↦ x) fun v hpc' hv ↦ outerRun hp h hsq hqb (j + 1) v hpc' hv
  · refine Eventually.bind (innerRun hp h hqb 0 u hp' hi) fun v ⟨hp'', ha⟩ ↦ ?_
    exact advance hp h hp'' ha (fun _ x ↦ x) fun w hpc' hw ↦ outerRun hp h hsq hqb (j + 1) w hpc' hw
termination_by cnt m - j
decreasing_by all_goals omega

end

end NativeRustcVmArm.Whir.SampleQueries

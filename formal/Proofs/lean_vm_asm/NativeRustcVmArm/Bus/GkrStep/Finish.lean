module

public import NativeRustcVmArm.Bus.GkrStep.Copy

/-! Return success after the copied point and the new values represent the model's state. -/

namespace NativeRustcVmArm.Bus.GkrStep

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.GkrStep
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVmArm.Bus.Gkr

set_option linter.concreteInstances false

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {g0 : GkrStateW} {m0 : MachineData} {k : Nat}

private theorem return_success (hp : Placed code k) (h : GkrStepPre a s0 g0 m0)
    {xs y vs : Array EW} {s : TState} {m : MachineData} (hd : Copied a s0 g0 m0 xs y vs s m) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m, Host.addrOf (k+b28Offset)⟩ := by
  refine Bus.Gkr.Fr.runBlock h.1 N_ge rfl hd.fr (b28_in_code.trans hp.1 (by native_decide)) run_b28 rfl rfl
    (by native_decide) (by native_decide) fun st hf hmem hm pc ↦ ?_
  simp only [PcOk] at pc
  refine at_pc (pc.trans (hp.label (j := b30Offset) label_15_at)) (exit_spec hp h hf ?_ ?_)
  · rw [hd.run]
    exact UInt64.toBitVec_inj.mp (reg_lit hm (r := .X0) (n := 1) rfl)
  · intro g' s' hr
    rw [hd.run] at hr
    cases hr
    rw [hmem]
    exact ⟨hd.ts, hd.stateAt⟩

/-- From the first child evaluation through the exact shared epilogue. -/
public theorem suffix_spec (hp : Placed code k) (h : GkrStepPre a s0 g0 m0) (hmle : MleSpec)
    {xs y h0 h1 h2 : Array EW} {s : TState} {m : MachineData}
    (hi : AtEval a s0 g0 m0 xs y h0 h1 h2 s m) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m, Host.addrOf (k+b19Offset)⟩ :=
  eval_spec hp h hmle hi (fun _ cp ↦ copy_spec hp h cp (fun _ hd ↦ return_success hp h hd))

end NativeRustcVmArm.Bus.GkrStep

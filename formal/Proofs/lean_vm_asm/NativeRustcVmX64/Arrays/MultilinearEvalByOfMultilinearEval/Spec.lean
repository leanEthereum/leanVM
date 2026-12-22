module

public import NativeRustcVmX64.Arrays.MultilinearEvalBy.Loops

/-! The exact x86-64 cubic `multilinear_eval_by` meets its inherited stream contract. -/

namespace NativeRustcVmX64.Arrays.MleOfMultilinearEval
open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Arrays.MleFrame
open NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval

set_option linter.concreteInstances false

public section

/-- The placed verifier helper writes its result at RDI, using the proved cubic multiplier. -/
theorem mleOfMultilinearEval_spec [Host] {p : Nat} (hp : Placed code p)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
      MleOfMultilinearEvalPre MleOfMultilinearEvalPost := by
  intro m hpre
  rw [hp.label NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval.entry_at]
  refine Eventually.bind (entry_step hp hpre) fun s h ↦ ?_
  have conclude (t : MachineState) (ht : t.pc = Host.addrOf (p + b19Offset)) (he : AtEnd m t.data) :
      Eventually (step1 Host.exe) (fun u ↦
        u.pc = retOf m ∧ rspOf u.data = rspOf m + 8#64 ∧ MleOfMultilinearEvalPost m u.data) t := by
    obtain ⟨hS, _, _, _, _, ho, _, _⟩ := hpre
    refine Eventually.mono (finish hp hS ho ht he) fun _ ⟨hpc, hsp, hv, hc, hs⟩ ↦ ?_
    refine ⟨hpc, hsp, ?_⟩
    have h := NativeRustcVm.Mle.stream_eq (slice m (reg m .rdx) (reg m .rcx))
      (slice m (reg m .r8) (reg m .r9))
    change NativeRustcVm.Mle.stream (pts m) (ents m) (fun _ ↦ none) = _ at h
    rw [h] at hv
    exact ⟨hv, hc, hs⟩
  rcases h with ⟨hpc, hO⟩ | ⟨hpc, he⟩
  · exact Eventually.bind (loops hp hmul hpre hpc hO) fun t ⟨ht, he⟩ ↦ conclude t ht he
  · exact conclude s hpc he

end
end NativeRustcVmX64.Arrays.MleOfMultilinearEval

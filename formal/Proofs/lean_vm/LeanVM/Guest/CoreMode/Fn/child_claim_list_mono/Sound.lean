/-
  LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.Sound

  `child_claim_list_mono`'s own routing facts, sound (`CoreMode/FnReg.lean`): its frame loops.
-/

module

public import LeanVM.Guest.EndExecCoreFn
import LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.EndExecCoreMono
import LeanVM.Guest.CoreMode.Gen.MonoWalkOk
public import LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.Data

namespace LeanVM.Guest.CoreMode.Own.child_claim_list_mono

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.EndExec

public section

/-- **Its frame loops' reads** (the gap walk, `mono_ok`). -/
theorem cmLoops_ok : ∀ c ∈ cmLoops, CmLoopOk c := by
  intro c hc r hr I hI σ bufs kids ht fn hf hk
  obtain ⟨hds, a, ha, haLt, hsub⟩ := cm_inst hr mono_ok hI ht hf hc hk
  rw [hds]
  exact ⟨a, ha, fun d hd ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega, hsub⟩

end

end LeanVM.Guest.CoreMode.Own.child_claim_list_mono

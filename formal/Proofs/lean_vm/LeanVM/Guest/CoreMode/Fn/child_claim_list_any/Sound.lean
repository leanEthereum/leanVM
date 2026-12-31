/-
  LeanVM.Guest.CoreMode.Fn.child_claim_list_any.Sound

  `child_claim_list_any`'s own routing facts, sound (`CoreMode/FnReg.lean`): its callees' reads of its claim table.
-/

module

public import LeanVM.Guest.EndExecCoreFn
import LeanVM.Guest.CoreMode.Fn.child_claim_list_any.AnyDown
import LeanVM.Guest.CoreMode.Gen.TermCallers
public import LeanVM.Guest.CoreMode.Fn.child_claim_list_any.Data

namespace LeanVM.Guest.CoreMode.Own.child_claim_list_any

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.EndExec

public section

set_option maxRecDepth 100000 in
/-- **Its checks.** -/
private theorem any_ok : AnyOk where
  origin := by decide +kernel
  loops := by decide +kernel
  last := by decide +kernel
  callees := by decide +kernel
  callers := Res.termCallers_all

/-- **Its callees' reads** (`any_inst`). -/
theorem cmLoops_ok : ∀ c ∈ cmLoops, CmLoopOk c := by
  intro c hc r hr I hI σ bufs kids ht fn hf hk
  obtain ⟨a, ha, haLt, hsub⟩ := any_inst hr any_ok hc hI ht hf hk
  have hds : c.2.2 = [0, 2] := by
    simp only [cmLoops, loops, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hc
    rcases hc with (rfl | rfl) | ⟨j, -, rfl⟩ <;> rfl
  rw [hds]
  exact ⟨a, ha, fun d hd ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega, hsub⟩

end

end LeanVM.Guest.CoreMode.Own.child_claim_list_any

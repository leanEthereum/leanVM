/-
  LeanVM.Guest.Memory.CalleeIdx

  A callee's index (`calleeIdx`) is its function's (`calleeIdx_spec`).
-/

module

import LeanVM.Guest.Memory.GuestCalleesOk
public import LeanVM.Guest.Memory.Family
import LeanVM.Guest.CoreIds

namespace LeanVM.Guest.Memory

open LeanVM.Core.Memory LeanVM.Core LeanVM.Guest

@[expose] public section

theorem calleeIdx_mem {j k : ℕ} {g : FnId} (h : calleeIdx j g = some k) : k ∈ Data.calleesJ j :=
  List.mem_of_find?_eq_some h

/-- **A callee's index is its function's.** -/
theorem calleeIdx_spec {j k : ℕ} {g : FnId} (h : calleeIdx j g = some k) :
    (coreProgram[k]?).map Fn.id = some g := by
  have hm := calleeIdx_mem h
  have hb : Nat.beq (k + 1) g = true := List.find?_some (p := fun k ↦ Nat.beq (k + 1) g) h
  have hk : k < coreProgram.length := by
    unfold Data.calleesJ at hm
    rcases hf : Data.calleeT.find j with _ | l
    · rw [hf] at hm; simp at hm
    · rw [hf] at hm
      have := NTree.find_all Data.calleeT_lt hf
      have := List.all_eq_true.mp this k hm
      simpa [coreProgram_length] using this
  rw [List.getElem?_eq_getElem hk, Option.map_some, coreProgram_getElem_id hk, Nat.eq_of_beq_eq_true hb]

end
end LeanVM.Guest.Memory

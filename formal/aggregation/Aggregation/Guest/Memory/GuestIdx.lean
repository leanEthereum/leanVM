/-
  Aggregation.Guest.Memory.GuestIdx

  The core index of a guest function, for the generated certificate families
  (`Memory/GuestWords`, `Memory/GuestCnt`).
-/

module

public import Aggregation.Guest.CoreIds
public import Aggregation.Guest.CoreData

namespace LeanVM.Guest

open Core

@[expose] public section

/-- The core index of a function of the guest: `g - 1`. -/
def coreIdx (g : FnId) : ℕ := g - 1

theorem coreIdx_getElem {j : ℕ} (h : j < coreProgram.length) : coreIdx coreProgram[j].id = j := by
  rw [coreIdx, coreProgram_getElem_id h, Nat.add_sub_cancel]

theorem coreIdx_of_name {j : ℕ} {g : FnId} (h : (coreProgram[j]?).map Fn.id = some g) :
    coreIdx g = j := by
  rcases hj : coreProgram[j]? with _ | fn
  · rw [hj] at h; exact absurd h (by simp)
  · rw [hj] at h
    obtain ⟨hlt, hfn⟩ := List.getElem?_eq_some_iff.mp hj
    simp only [Option.map_some, Option.some.injEq] at h
    rw [← h, ← hfn, coreIdx_getElem hlt]

end
end LeanVM.Guest

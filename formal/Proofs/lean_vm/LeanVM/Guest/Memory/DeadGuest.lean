/-
  LeanVM.Guest.Memory.DeadGuest

  The guest's dead values (`ProgDeadOk coreProgram deadList`): `main_loop2` and `main_loop3` name them only as a
  range row's unread second output, every other function not at all.
-/

module

public import LeanVM.Guest.Memory.DeadLoop2
public import LeanVM.Guest.Memory.DeadLoop3
import LeanVM.Guest.CoreIds
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.CoreRef

namespace LeanVM.Guest.Memory

open LeanVM.Core LeanVM.Core.Memory

@[expose] public section

theorem deadFn_loop2 : fnDeadOk (deadList (fn_idx% «main_loop2»)) (fn% «main_loop2») = true := by
  simp only [fnDeadOk, Bool.and_eq_true]
  exact ⟨deadBody_loop2, by decide +kernel⟩

theorem deadFn_loop3 : fnDeadOk (deadList (fn_idx% «main_loop3»)) (fn% «main_loop3») = true := by
  simp only [fnDeadOk, Bool.and_eq_true]
  exact ⟨deadBody_loop3, by decide +kernel⟩

/-- A function of the program with the index of a found one is that one. -/
theorem fn_eq_find {fn g : Fn} {n : FnId} (hfn : fn ∈ coreProgram) (hid : fn.id = n)
    (hg : coreProgram.find? n = some g) : fn = g := by
  have hgi : g.id = n := by simpa using List.find?_some hg
  exact List.inj_on_of_nodup_map coreProgram_ids_nodup hfn (List.mem_of_find?_eq_some hg) (hid.trans hgi.symm)

/-- **No statement of the guest names a dead value but as a range row's unread second output.** -/
theorem deadOk_guest : ProgDeadOk coreProgram deadList := by
  intro fn hfn
  by_cases h2 : fn.id = fn_idx% «main_loop2»
  · rw [h2, fn_eq_find hfn h2 (coreProgram_find?_at (j := idx% «main_loop2») rfl)]
    exact deadFn_loop2
  by_cases h3 : fn.id = fn_idx% «main_loop3»
  · rw [h3, fn_eq_find hfn h3 (coreProgram_find?_at (j := idx% «main_loop3») rfl)]
    exact deadFn_loop3
  have : deadList fn.id = [] := by simp [deadList, h2, h3]
  rw [this]
  simp [fnDeadOk, listDeadOk_nil]

end

end LeanVM.Guest.Memory

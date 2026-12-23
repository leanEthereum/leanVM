/-
  LeanVM.Guest.Compiled.Cpl.Whole

  Whole-program completeness at the guest: the compiled guest runs from `main`'s entry to the
  final registers on the honest memory of every run of its core IR, within the budget.
-/

module

public import LeanVM.Compiler.Complete.ProgramDone
public import LeanVM.Guest.Compiled.Cpl.Placed

/-!
# The guest's functions pass the completeness conditions

`guestConds`: every function of the guest passes the per-function conditions of `Complete.FnConds`
(`GuestChecks.complete`, by `Complete.fnConds_of_check`).
-/

namespace LeanVM.Guest.Compiled.Cpl

open LeanVM.Compiler LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory

@[expose] public section

/-- A function of a compiled program has one placement. -/
theorem placedAs_unique {κ : ℕ} {W : World κ} (hW : W.Compiled) {tf : TracedFn} {pf pf' : Placed}
    (h : World.PlacedAs W tf pf) (h' : World.PlacedAs W tf pf') : pf = pf' := by
  obtain ⟨hn, hnd⟩ := Complete.placed_names hW
  exact List.inj_on_of_nodup_map (hn ▸ hnd) h.1 h'.1 (h.2.trans h'.2.symm)

set_option linter.concreteInstances false

variable [checks : GuestChecks]

omit checks in
/-- Every function's index is below a tail key. -/
theorem guest_id_short {tf : TracedFn} (htf : tf ∈ W0.p) : tf.core.id < 2048 := by
  rw [W0_p] at htf
  obtain ⟨j, h1, h2, rfl⟩ := mem_guestTraced htf
  show (coreOf j).id < 2048
  rw [coreOf_id h1 h2]
  exact Nat.lt_of_lt_of_le h2 (by decide)

/-- **Every function of the guest passes the per-function conditions.** -/
theorem guestConds : ∀ tf ∈ W0.p, Complete.FnConds W0 tf := by
  intro tf htf
  have hs := guest_id_short htf
  have htf' := htf
  rw [W0_p] at htf
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp htf
  rw [← List.getD_eq_getElem _ default hi] at he
  subst he
  refine Complete.fnConds_of_check W0_compiled GuestPlaced.guest_placed.shared htf' ?_ hs ?_
  · exact beq_iff_eq.mp (List.all_eq_true.mp guest_loopNames _ (W0_p ▸ htf'))
  · intro pf hp
    rw [W0_loops, ← placedAs_unique W0_compiled (guest_placed hi) hp]
    exact checks.complete i (GuestPiece.guestTraced_length ▸ hi)

end
end LeanVM.Guest.Compiled.Cpl


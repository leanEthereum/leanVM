/-
  LeanVM.Guest.Compiled.Cpl.Whole

  Whole-program completeness at the guest: the compiled guest runs from `main`'s entry to the
  final registers on the honest memory of every run of its core IR, within the budget.
-/

module

public import LeanVM.Compiler.Complete.ProgramDone
public import LeanVM.Guest.Compiled.Cpl.Placed

/-!
# Whole-program completeness at the guest

`guestConds`: every function of the guest passes the per-function conditions of `ProgramCompleteStmt`
(`GuestChecks.complete`, by `Complete.fnConds_of_check`). Then
`guest_run_complete` is `program_complete` at `W0`, the guest compiled (`guest_compiles`), counting no arms separately.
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

/-- **The guest is complete through the back end**: on the honest memory of every run of its
core IR at the back end's frame sizes and cells, the compiled guest runs from `main`'s entry at
frame `g^0` to the final registers, within each running instance's placed path maxima summed
over the call tree. -/
theorem guest_run_complete : ∀ (hdr : E × E) (rd : Reader) (T : Tree), T.name = 1 →
    HonestAt W0.core W0.fsB W0.hdrB W0.cellsB hdr T W0.cellB rd [] [] →
    ∃ c : Opcode → ℕ, RunC W0.prog (W0.honestB hdr T) ⟨addressOfIndex (W0.ent 1), 1⟩
      (Registers.final W0.prog) c ∧ ∀ op, c op ≤ W0.progCost (fun _ => false) T op :=
  Complete.program_complete W0 W0_compiled guestConds (fun _ => false)

end
end LeanVM.Guest.Compiled.Cpl

/-- info: 'LeanVM.Guest.Compiled.Cpl.guest_run_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Compiled.Cpl.guest_run_complete

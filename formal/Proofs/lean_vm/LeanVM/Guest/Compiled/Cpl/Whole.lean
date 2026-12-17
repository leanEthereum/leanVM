/-
  LeanVM.Guest.Compiled.Cpl.Whole

  Whole-program completeness at the guest: the compiled guest runs from `main`'s entry to the
  final registers on the honest memory of every run of its core IR, within the budget.
-/

module

public import LeanVM.Compiler.Complete.ProgramDone
public import LeanVM.Guest.Compiled.Cpl.Eval.All
public import LeanVM.Guest.Compiled.Cpl.Placed

/-!
# Whole-program completeness at the guest

`guestConds`: every function of the guest passes the per-function conditions of
`ProgramCompleteStmt`, from the per-function test `cplOkAll` (its scoped, no-self-call and
temporaries-apart components and its static test's loop component) and its name shorter than 256
bytes (`guest_names_short`, by the kernel). Then
`guest_run_complete` is `program_complete` at `W0`, the guest compiled by the back end
(`guest_compiles`), counting no arms separately.
-/

namespace LeanVM.Guest.Compiled.Cpl

open LeanVM.Compiler LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory

@[expose] public section

/-- A function of a compiled program has one placement. -/
theorem placedAs_unique {κ : ℕ} {W : World κ} (hW : W.Compiled) {tf : TracedFn} {pf pf' : Placed}
    (h : Complete.World.PlacedAs W tf pf) (h' : Complete.World.PlacedAs W tf pf') : pf = pf' := by
  obtain ⟨hn, hnd⟩ := Complete.placed_names hW
  exact List.inj_on_of_nodup_map (hn ▸ hnd) h.1 h'.1 (h.2.trans h'.2.symm)

/-- Every function's name is shorter than a tail key, in bytes (the kernel reads a string's bytes
fast, its characters slowly). -/
theorem guest_names_short : coreProgram.all (fun g => Nat.blt g.name.utf8ByteSize 256) = true := by
  decide +kernel

theorem guest_name_short {tf : TracedFn} (htf : tf ∈ W0.p) : tf.core.name.utf8ByteSize < 256 := by
  have hc : W0.core = coreProgram := guestWorld_core
  have hm : tf.core ∈ coreProgram := by
    rw [← hc]; exact List.mem_map_of_mem htf
  exact Nat.blt_eq.mp (List.all_eq_true.mp guest_names_short _ hm)

/-- **Every function of the guest passes the per-function conditions.** -/
theorem guestConds : ∀ tf ∈ W0.p, Complete.FnConds W0 tf := by
  intro tf htf
  have hsh := guest_name_short htf
  rw [W0_p] at htf
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp htf
  have hi' : i < core_count% := GuestPiece.guestTraced_length ▸ hi
  obtain ⟨hat, hpa, -⟩ := guest_placed hi
  have hF := cplOkWith_spec (cplOkWith_of hat (CplEval.cplOkAll i hi'))
  rw [← List.getD_eq_getElem _ default hi] at hsh ⊢
  exact ⟨hF.isScoped, hF.noSelf, hF.sfacts.loop,
    fun pf hp => placedAs_unique W0_compiled hpa hp ▸ hF.apart, hsh⟩

/-- **The guest is complete through the back end**: on the honest memory of every run of its
core IR at the back end's frame sizes and cells, the compiled guest runs from `main`'s entry at
frame `g^0` to the final registers, within each running instance's placed path maxima summed
over the call tree. -/
theorem guest_run_complete : ∀ (hdr : E × E) (rd : Reader) (T : Tree), T.name = "main" →
    HonestAt W0.core W0.fsB W0.hdrB W0.cellsB hdr T W0.cellB rd [] [] →
    ∃ c : Opcode → ℕ, RunC W0.prog (W0.honestB hdr T) ⟨addressOfIndex (W0.ent "main"), 1⟩
      (Registers.final W0.prog) c ∧ ∀ op, c op ≤ W0.progCost (fun _ => false) T op :=
  Complete.program_complete W0 W0_compiled guestConds (fun _ => false)

end
end LeanVM.Guest.Compiled.Cpl

/-- info: 'LeanVM.Guest.Compiled.Cpl.guest_run_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Compiled.Cpl.guest_run_complete

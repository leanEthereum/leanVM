/-
  LeanVM.Guest.Compiled.Cpl.WholeChecked

  The guest passes every check of a compiled program, and its completeness from a core run.
-/

module

public import LeanVM.Compiler.Complete.ProgramDone
public import LeanVM.Compiler.Complete.CoreHonest
public import LeanVM.Compiler.Complete.Checked
public import LeanVM.Guest.Compiled.Cpl.Whole

/-!
# The guest, checked

`guest_checked`: the guest's world `W0` is `World.Checked`, from `W0_compiled`, the per-function conditions
(`guestConds`) and the checks the executor's completeness reads (`GuestChecks.moded`: the loop shape, the
jump tables' slots).
-/

namespace LeanVM.Guest.Compiled.Cpl

open LeanVM.Compiler LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory

@[expose] public section

set_option linter.concreteInstances false

variable [checks : GuestChecks]

/-- **The loop shape and the jump tables of a function of the guest**, at its placement. -/
theorem guest_mOk {tf : TracedFn} (htf : tf ∈ W0.p) {pf : Placed}
    (hp : World.PlacedAs W0 tf pf) :
    Complete.loopFnB GuestPiece.loopsG tf = true ∧
      Complete.loopB GuestPiece.loopsG tf pf = true ∧ 
        tablesB GuestPiece.slotsG tf.core.id pf.fn.body = true := by
  rw [W0_p] at htf
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp htf
  have hi' : i < core_count% := GuestPiece.guestTraced_length ▸ hi
  have hpa := guest_placed hi
  rw [← List.getD_eq_getElem _ default hi] at hp ⊢
  rw [← placedAs_unique W0_compiled hpa hp]
  exact let F := checks.moded i hi'; ⟨F.loopFn, F.loop, F.tables⟩

theorem guest_loopFn : ∀ tf ∈ W0.p, Complete.loopFnB (loopTable W0.p) tf = true := by
  intro tf htf
  rw [W0_loops]
  have hn : tf.core.id ∈ W0.placed.map (·.fn.id) := by
    rw [(Complete.placed_names W0_compiled).1]
    exact List.mem_map_of_mem htf
  obtain ⟨pf, hpf, hpn⟩ := List.mem_map.mp hn
  exact (guest_mOk htf ⟨hpf, hpn⟩).1

theorem guest_loop : ∀ tf ∈ W0.p, ∀ pf, World.PlacedAs W0 tf pf →
    Complete.loopB (loopTable W0.p) tf pf = true := by
  intro tf htf pf hp
  rw [W0_loops]
  exact (guest_mOk htf hp).2.1

theorem guest_tables : ∀ tf ∈ W0.p, ∀ pf, World.PlacedAs W0 tf pf →
    tablesB W0.slots tf.core.id pf.fn.body = true :=
  fun _ htf _ hp => (guest_mOk htf hp).2.2

/-- **The guest passes every check of a compiled program.** -/
theorem guest_checked : W0.Checked :=
  ⟨W0_compiled, guestConds, guest_loopFn, guest_loop, guest_tables⟩

end
end LeanVM.Guest.Compiled.Cpl

/-- info: 'LeanVM.Guest.Compiled.Cpl.guest_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Compiled.Cpl.guest_checked


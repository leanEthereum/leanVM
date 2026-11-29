/-
  LeanVM.Guest.Compiled.Cpl.WholeChecked
  The checked back end accepts the guest, and the guest's completeness from a core run through
  `program_complete_checked`.
-/

module

public import LeanVM.Compiler.Complete.ProgramChecked
public import LeanVM.Guest.Compiled.Cpl.Whole
public import LeanVM.Guest.Compiled.K.MAll

/-!
# The guest through the checked back end

`guest_compileChecked`: the checked back end accepts the guest's traced program with the code of
`W0`, from `guest_compiles` (`W0_compiled`), the per-function conditions already decided by the
kernel (`guestConds`, from `CplEval.cplOkAll`) and the checked back end's own checks (modedness,
the loop shape, the jump tables' slots) the kernel decides for every entry (`KEval.mOkAll`,
`Guest/Compiled/K/M*`): `guest_moded`, `guest_loopFn`, `guest_loop`, `guest_tables`.
`guest_core_complete_checked`: `program_complete_checked` at `W0`.
-/

namespace LeanVM.Guest.Compiled.Cpl

open LeanVM.Compiler LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory

@[expose] public section

/-- **The checked back end's checks of a function of the guest**, at its placement. -/
theorem guest_mOk {tf : TracedFn} (htf : tf ∈ W0.p) {pf : Placed}
    (hp : Complete.World.PlacedAs W0 tf pf) :
    modedB tf pf = true ∧ Complete.loopFnB GuestPiece.loopsG tf = true ∧
      Complete.loopB GuestPiece.loopsG tf pf = true ∧ tablesB GuestPiece.slotsG pf.fn.body = true := by
  rw [W0_p] at htf
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp htf
  have hi' : i < core_count% := GuestPiece.guestTraced_length ▸ hi
  obtain ⟨hat, hpa, -⟩ := guest_placed hi
  rw [← List.getD_eq_getElem _ default hi] at hp ⊢
  rw [← placedAs_unique W0_compiled hpa hp]
  exact mOkWith_spec (mOkWith_of_at hat (KEval.mOkAll i hi'))

theorem guest_moded : ∀ tf ∈ W0.p, ∀ pf, Complete.World.PlacedAs W0 tf pf → modedB tf pf = true :=
  fun _ htf _ hp => (guest_mOk htf hp).1

theorem guest_loopFn : ∀ tf ∈ W0.p, Complete.loopFnB (loopTable W0.p) tf = true := by
  intro tf htf
  rw [W0_loops]
  have hn : tf.core.name ∈ W0.placed.map (·.fn.name) := by
    rw [(Complete.placed_names W0_compiled).1]
    exact List.mem_map_of_mem htf
  obtain ⟨pf, hpf, hpn⟩ := List.mem_map.mp hn
  exact (guest_mOk htf ⟨hpf, hpn⟩).2.1

theorem guest_loop : ∀ tf ∈ W0.p, ∀ pf, Complete.World.PlacedAs W0 tf pf →
    Complete.loopB (loopTable W0.p) tf pf = true := by
  intro tf htf pf hp
  rw [W0_loops]
  exact (guest_mOk htf hp).2.2.1

theorem guest_tables : ∀ pf ∈ W0.placed, tablesB W0.slots pf.fn.body = true := by
  intro pf hpf
  have hn : pf.fn.name ∈ W0.p.map (·.core.name) := by
    rw [← (Complete.placed_names W0_compiled).1]
    exact List.mem_map_of_mem hpf
  obtain ⟨tf, htf, htn⟩ := List.mem_map.mp hn
  exact (guest_mOk htf ⟨hpf, htn.symm⟩).2.2.2

/-- **The checked back end accepts the guest.** -/
theorem guest_compileChecked : compileChecked W0.p = .ok (W0.fns, W0.slots) :=
  compileChecked_of W0 W0_compiled.1 guestConds guest_moded guest_loopFn guest_loop guest_tables

/-- **The guest is complete through the checked back end from a run of its core IR.** -/
theorem guest_core_complete_checked : ∀ (hdr : E × E) (T : Tree)
    (M : MemoryImage (logMem (T.total W0.fsB))), T.name = "main" →
    T.Valid W0.core M.read [] [] → T.BufsOk W0.core →
    T.Placed W0.core W0.fsB W0.cellB (0, T.block W0.fsB W0.core.loop) →
    T.LoadsIn W0.core W0.fsB W0.cellB (fun i => i < 2) (0, T.block W0.fsB W0.core.loop) →
    M.read (addressOfIndex 0) = some hdr.1 → M.read (addressOfIndex 1) = some hdr.2 →
    T.total W0.fsB ≤ 2 ^ 30 →
    (∀ q ∈ T.eqns W0.core, ∃ i : Fin (2 ^ logMem (T.total W0.fsB)), q.1 = addressOfIndex i) →
    ∃ ν : ℕ → String → Val → V → E, ∃ c : Opcode → ℕ,
      RunC W0.prog (W0.honestB hdr (T.retemp W0.core W0.fsB ν (0, T.block W0.fsB W0.core.loop)))
        ⟨addressOfIndex (W0.ent "main"), 1⟩ (Registers.final W0.prog) c ∧
      ∀ op, c op ≤ W0.progCost (fun _ => false)
        (T.retemp W0.core W0.fsB ν (0, T.block W0.fsB W0.core.loop)) op :=
  Complete.program_complete_checked W0 guest_compileChecked W0_compiled.2 (fun _ => false)

end
end LeanVM.Guest.Compiled.Cpl

/-- info: 'LeanVM.Guest.Compiled.Cpl.guest_compileChecked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Compiled.Cpl.guest_compileChecked

/-- info: 'LeanVM.Guest.Compiled.Cpl.guest_core_complete_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Compiled.Cpl.guest_core_complete_checked

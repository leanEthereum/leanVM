/-
  LeanVM.Guest.B1.Main.ExpTablesAt

  `exponent_tables` placed at a frame pointer: its table in its frame, returned.
-/

module

public import LeanVM.Guest.B1.Bits.Tables
import LeanVM.Guest.B1.Da.AtBase
import LeanVM.Guest.LitRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Core.Memory.Straight
import LeanVM.Guest.Memory.GuestWf
public import LeanVM.Guest.Memory.LiftPure
import LeanVM.Core.Value.Bits
import Mathlib.Data.List.GetD

/-!
# `exponent_tables`, placed

`exponent_tables` writes the table, its bit windows and its split tables (`expTabAllWords`) in a run of
its frame, from `b = etB fp`. `et_at`: on a memory holding them, it holds at `fp` by its frame,
returning `g^b` and claiming the run.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory
open LeanVM.Protocol.Verifier (gen eOfNat)
open LeanVM.Guest.B1.Da (relAtIn_atoms blockAtoms_atoms)

@[expose] public section

/-- Where the table's run starts in `exponent_tables`' frame (`EtPlaced`): past the return target,
the returned word and the frame's own pointer. -/
def etAt : ℕ := 4

/-- The table's first word, `exponent_tables` placed at `fp`. -/
abbrev etB (fp : ℕ) : ℕ := fp + etAt

/-- **The table's run lies at `etAt` in its frame**: what the back end's placement gives. -/
def EtPlaced (fs : FnId → ℕ) (cert : FnId → V → ℕ) : Prop :=
  cert fn_idx% «exponent_tables» (.n 0) = etAt ∧ etAt + lit% B1.expTabN ≤ fs fn_idx% «exponent_tables»

/-- **`EtPlaced` where every frame run fits its frame** and the run's first cell is `etAt`. -/
theorem etPlaced_of {fs : FnId → ℕ} {cert : FnId → V → ℕ} (hfit : Lift.RunsFit fs cert)
    (hc : cert fn_idx% «exponent_tables» (.n 0) = etAt) : EtPlaced fs cert := by
  refine ⟨hc, ?_⟩
  have ha : Atom.frameAddr (.n lit% B1.expTabN) etRun ∈ blockAtoms (Fn.body fn% «exponent_tables») := by
    rw [exponent_tables_body, blockAtoms_atoms]
    simp [etAs]
  have h := hfit _ _ find_exponent_tables _ _ _ ha
  rw [hc] at h
  simpa using h

private theorem et_lists : etAs.all (fun a => !atomAllocB a) = true ∧
    etAs.filterMap atomAddr? = [(.n lit% B1.expTabN, .n 0)] ∧
    etAs.filterMap atomRun? = [(.n 0, lit% B1.expTabN)] ∧ etAs.filterMap atomLoad? = [] := by
  decide +kernel

theorem expTables_of_reads {rd : Reader} {b : ℕ} (h : ReadsAt rd (gen ^ b) expTabAllWords) :
    ExpTables rd (gen ^ b) ∧ ExpWinTab rd (gen ^ b) ∧ ExpSplitTab rd (gen ^ b) :=
  (expTabAll_iff rd _).2 fun o ho => by
    have := h o (by rw [length_expTabAllWords]; exact ho)
    have e : expTabAllWords[o]'(by rw [length_expTabAllWords]; exact ho) = expTabWord o := by
      rw [← List.getD_eq_getElem _ 0, expTabAllWords_getD, ite_pos' ho]
    rwa [e] at this

/-- **`exponent_tables` at `fp`**, on a memory holding its table: its frame alone, the table in it. -/
theorem et_at {fs : FnId → ℕ} {cert : FnId → V → ℕ} (hp : EtPlaced fs cert) {rd : Reader} {fp : ℕ} {R : ℕ → Prop}
    (hm : ExpTables rd (gen ^ etB fp) ∧ ExpWinTab rd (gen ^ etB fp) ∧ ExpSplitTab rd (gen ^ etB fp)) :
    RelAtIn coreProgram fs cert rd R (fun i => etB fp ≤ i ∧ i < etB fp + lit% B1.expTabN) fp
      (fs fn_idx% «exponent_tables») fn_idx% «exponent_tables» [] [gen ^ etB fp] := by
  obtain ⟨hna, haddr, hrun, hload⟩ := et_lists
  refine relAtIn_atoms find_exponent_tables exponent_tables_body (by
    rw [Program.loop_of_find? find_exponent_tables]; decide +kernel) hna rfl
    (etAs_hold ((expTabAll_iff rd _).1 hm)) (etσ_ret _) (fun q hq => ?_) (fun q hq => ?_) fun i hi => ?_
  · rw [haddr, List.mem_singleton] at hq
    subst hq
    exact (etσ_ptr _).trans (by rw [gen_pow_eq_ofK, hp.1])
  · rw [hload] at hq
    exact absurd hq List.not_mem_nil
  · refine ⟨(.n 0, lit% B1.expTabN), by rw [hrun]; exact List.mem_singleton_self _, ?_, ?_⟩
    · rw [hp.1]; exact hi.1
    · rw [hp.1]; exact hi.2

end
end LeanVM.Guest.B1.Main

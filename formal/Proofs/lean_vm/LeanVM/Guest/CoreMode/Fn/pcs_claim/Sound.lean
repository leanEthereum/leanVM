/-
  LeanVM.Guest.CoreMode.Fn.pcs_claim.Sound

  The semantic contracts of `pcs_claim`'s cells, sound (`CoreMode/FnReg.lean`).
-/

module

public import LeanVM.Guest.CoreMode.Fn.pcs_claim.Data
public import LeanVM.Guest.CoreMode.Fam.HashSemDefs
public import LeanVM.Guest.EndExecCoreFn
import LeanVM.Guest.CoreMode.Fn.pcs_claim.Sem
import LeanVM.Guest.CoreMode.Fam.SemReg

namespace LeanVM.Guest.CoreMode.Own.pcs_claim

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec

public section

/-- A contract of its list in the registry. -/
theorem sems_at {f : FnId} {S : SemC} (h : (f, S) ∈ sems) : FnReg.semOf f = some S :=
  semOf_of_mem (FnReg.sems_of_pcs_claim _ h)

/-- The callees it gives no contract have none. -/
theorem sems_none : FnReg.semOf (fn_idx% «pcs_element») = none ∧ FnReg.semOf (fn_idx% «pcs_lane») = none ∧
    FnReg.semOf (fn_idx% «pcs_ood_coordinate») = none ∧ FnReg.semOf (fn_idx% «pcs_claim») = none := by
  decide +kernel

/-- **Its semantic contracts' obligations**, the hashes' entry sets as their owner registers them. -/
theorem semFns_ok_of (hk : FnReg.semOf (fn_idx% «pcs_keccak») = some pcsKeccakSem)
    (hs : FnReg.semOf (fn_idx% «pcs_shake») = some pcsShakeSem) : ∀ c ∈ semFns, SemFnOk c := by
  intro c hc
  obtain ⟨helem, hlane, hood, hclaim⟩ := sems_none
  simp only [semFns, List.mem_cons, List.not_mem_nil, or_false] at hc
  have none_of : ∀ {l : List CRun}, (∀ q ∈ l, false = true) → l = [] := fun h ↦
    List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (h q hq)
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> intro r _ I _ σ bufs kids _ Cf hfind hsm hxpre hxpost _ _ _ σ' _ _ hB <;>
    change coreProgram.find? _ = some Cf.fn at hfind <;>
    have hid := Program.id_of_find? hfind
  · exact pair_semF hfind (by rw [hsm, hid]; exact sems_at (by simp [sems])) (by rw [hsm]; exact helem) (none_of hxpre)
      (none_of hxpost)
  · exact odd_semF hfind (by rw [hsm, hid]; exact sems_at (by simp [sems])) (by rw [hsm]; exact helem) (none_of hxpre)
      (none_of hxpost)
  · exact loop0_semF hfind (by rw [hsm, hid]; exact sems_at (by simp [sems]))
      (by rw [hsm]; exact sems_at (by simp [sems])) (none_of hxpre) (none_of hxpost) hB.holds
  · exact loop1_semF hfind (by rw [hsm, hid]; exact sems_at (by simp [sems])) (by rw [hsm]; exact hood)
      (fun q hq ↦ beq_iff_eq.mp (hxpre q hq)) (none_of hxpost)
  · exact claim_semF hfind (by rw [hsm, hid]; exact hclaim) (by rw [hsm]; exact hlane)
      (by rw [hsm]; exact sems_at (by simp [sems])) (by rw [hsm]; exact sems_at (by simp [sems]))
      (by rw [hsm]; exact hk) (by rw [hsm]; exact hs) (by rw [hsm]; exact sems_at (by simp [sems]))
      (none_of hxpre) (none_of hxpost) hB.holds

end

end LeanVM.Guest.CoreMode.Own.pcs_claim

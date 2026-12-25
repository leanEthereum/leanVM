/-
  LeanVM.Guest.CoreMode.Fn.pcs_claim.Sound

  The semantic contracts of `pcs_claim`'s cells and its own residual family, sound
  (`CoreMode/FnReg.lean`).
-/

module

public import LeanVM.Guest.CoreMode.Fn.pcs_claim.Data
public import LeanVM.Guest.CoreMode.Fn.pcs_claim.Fam
public import LeanVM.Guest.EndExecCoreFn
import LeanVM.Guest.CoreMode.Fn.pcs_claim.Sem
import LeanVM.Guest.CoreMode.Fn.pcs_claim.Res
import LeanVM.Guest.CoreMode.Fn.pcs_keccak.Sound
import LeanVM.Guest.CoreMode.Fn.pcs_shake.Sound
import LeanVM.Guest.CoreMode.Fam.SemReg
import LeanVM.Guest.CoreMode.Fam.RefAll

namespace LeanVM.Guest.CoreMode.Own.pcs_claim

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory
    LeanVM.Guest.EndExec

public section

/-- A contract of its list in the registry. -/
theorem sems_at {f : FnId} {S : SemC} (h : (f, S) ∈ sems) : FnReg.semOf f = some S :=
  semOf_of_mem (FnReg.sems_of_pcs_claim _ h)

/-- The callees it gives no contract have none. -/
theorem sems_none :
    FnReg.semOf (fn_idx% «pcs_element») = none ∧ FnReg.semOf (fn_idx% «pcs_lane») = none ∧
    FnReg.semOf (fn_idx% «pcs_ood_coordinate») = none ∧
        FnReg.semOf (fn_idx% «pcs_claim») = none := by
  decide +kernel

/-- **Its semantic contracts' obligations hold**, the hashes' entry sets the registry's
(`sem_keccak`, `sem_shake`). -/
theorem semFns_ok : ∀ c ∈ semFns, SemFnOk c := by
  intro c hc
  obtain ⟨helem, hlane, hood, hclaim⟩ := sems_none
  simp only [semFns, List.mem_cons, List.not_mem_nil, or_false] at hc
  have none_of : ∀ {l : List CRun}, (∀ q ∈ l, false = true) → l = [] := fun h ↦
    List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (h q hq)
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    intro r _ I _ σ bufs kids _ Cf hfind hsm hxpre hxpost _ _ _ σ' _ _ hB <;>
    change coreProgram.find? _ = some Cf.fn at hfind <;>
    have hid := Program.id_of_find? hfind
  · exact pair_semF hfind (by rw [hsm, hid]; exact sems_at (by simp [sems]))
      (by rw [hsm]; exact helem) (none_of hxpre)
      (none_of hxpost)
  · exact odd_semF hfind (by rw [hsm, hid]; exact sems_at (by simp [sems]))
      (by rw [hsm]; exact helem) (none_of hxpre)
      (none_of hxpost)
  · exact loop0_semF hfind (by rw [hsm, hid]; exact sems_at (by simp [sems]))
      (by rw [hsm]; exact sems_at (by simp [sems])) (none_of hxpre) (none_of hxpost) hB.holds
  · exact loop1_semF hfind (by rw [hsm, hid]; exact sems_at (by simp [sems]))
      (by rw [hsm]; exact hood)
      (fun q hq ↦ beq_iff_eq.mp (hxpre q hq)) (none_of hxpost)
  · exact claim_semF hfind (by rw [hsm, hid]; exact hclaim) (by rw [hsm]; exact hlane)
      (by rw [hsm]; exact sems_at (by simp [sems])) (by rw [hsm]; exact sems_at (by simp [sems]))
      (by rw [hsm]; exact pcs_keccak.sem_keccak) (by rw [hsm]; exact pcs_shake.sem_shake)
      (by rw [hsm]; exact sems_at (by simp [sems])) (none_of hxpre) (none_of hxpost) hB.holds

/-- **Its family holds** at every honest instance (`claimFam_holds`): the instance's path has the
size's words before the first hash (`claim_size`). -/
theorem fams_ok : ∀ c ∈ fams, OwnOk c := by
  simp only [fams, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  intro r hr I hI σ bufs kids ht fn hf x hx
  change coreProgram.find? (fn_idx% «pcs_claim») = some fn at hf
  obtain ⟨args, rets, hval⟩ := inst_valid' hr hI ht
  obtain ⟨fn', hf', -, es, vs, hw, -, hes, -⟩ := hval
  obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hf')
  have hb : claimB fn = true := by simpa [hf] using claim_facts
  have hends : endsB fn.body = true := by
    simp only [claimB, Bool.and_eq_true] at hb
    exact hb.1.1.1.1
  obtain ⟨hfall, -⟩ := ends_walk hends hw
  obtain ⟨eC, eD, hC, hsplit⟩ := walk_take hfall 95
  obtain ⟨k, hk, eNsel, eNg, ePairs, hpar, -⟩ := claim_size (rd := r.img.read) hb hC fun e he ↦
    hes e (by rw [hsplit]; exact List.mem_append_left _ he)
  exact claimFam_holds hk eNsel eNg ePairs hpar hx

end

end LeanVM.Guest.CoreMode.Own.pcs_claim

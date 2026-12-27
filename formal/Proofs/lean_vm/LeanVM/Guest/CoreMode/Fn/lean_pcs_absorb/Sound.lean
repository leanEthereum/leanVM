/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_absorb.Sound

  `lean_pcs_absorb`'s own routing fact, sound (`CoreMode/FnReg.lean`): its exponent fact, from its range
  check.
-/

module

public import LeanVM.Guest.CoreMode.Fn.lean_pcs_absorb.Data
public import LeanVM.Guest.EndExecCoreFn
import LeanVM.Guest.CoreMode.Fam.FamDefs
import LeanVM.Guest.CoreMode.Fam.RefAll
import LeanVM.Guest.CoreMode.Fam.ResF
import LeanVM.Guest.CoreMode.Fam.PRef
import LeanVM.Guest.B1.Common.Find
import Clean.Circuit.Explicit

/-!
# `lean_pcs_absorb`'s exponent fact

`lean_pcs_absorb` range checks `pairs_g` below `g^(LEAN_PCS_MAX_BLOCK_PAIRS + 1)` before anything else, so at
every honest instance `pairs_g = g^p`, `p ≤ LEAN_PCS_MAX_BLOCK_PAIRS` (`Res.rcBound` on its top-level
atoms, decided by the kernel on its body).
-/

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_absorb

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory
    LeanVM.Guest.EndExec

public section

/-- **The kernel's check of its body**: the range check of its second parameter, `pairs_g`. -/
theorem absorb_rc : Res.rcBound (Res.topAtoms (fn% «lean_pcs_absorb»).body) (.n 1) =
      some (guest_const% LEAN_PCS_MAX_BLOCK_PAIRS + 1) ∧ (fn% «lean_pcs_absorb»).params = [.n 0, .n 1] := by
  decide +kernel

/-- **Its exponent fact holds**: its range check's bound (`rcBound_sound`). -/
theorem expFacts_ok : ∀ c ∈ expFacts, ExpOk c := by
  simp only [expFacts, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  intro r hr J hJ σ bufs kids ht fn hf v hv
  have hκ : r.κ ≤ 32 := le_trans hr.log28 (by norm_num)
  obtain rfl : fn = fn% «lean_pcs_absorb» := Option.some.inj (hf.symm.trans (find% «lean_pcs_absorb»))
  obtain ⟨hrc, hpar⟩ := absorb_rc
  rw [hpar] at hv
  obtain rfl : V.n 1 = v := Option.some.inj hv
  obtain ⟨args, rets, hval⟩ := inst_valid' hr hJ ht
  obtain ⟨fn', hf', -, es, vs, hw, -, hes, -⟩ := hval
  obtain rfl : fn% «lean_pcs_absorb» = fn' := Option.some.inj ((find% «lean_pcs_absorb»).symm.trans hf')
  exact rcBound_sound hκ r.img (fun a ha ↦ hes _ (EndExec.topAtoms_on_path hw ha)) hrc

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_absorb

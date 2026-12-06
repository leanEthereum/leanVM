/-
  LeanVM.Guest.CoreMode.Fn.level_repeats.Sound

  `level_repeats`'s own routing facts, sound (`CoreMode/FnReg.lean`): its exponent facts, carried down from its callers
  (`EndExec.expOk_of_carry`); its semantic contracts' obligations (`lrp_semAt`, `lrpLoop_semAt`).
-/

module

import LeanVM.Guest.CoreMode.Fam.ResExpC
public import LeanVM.Guest.CoreMode.Fn.level_repeats.Data
import LeanVM.Guest.CoreMode.Fn.level_repeats.SemAt
import LeanVM.Guest.CoreMode.Fn.level_repeats.LmQ
import LeanVM.Guest.CoreMode.Fam.SemReg
public import LeanVM.Guest.EndExecCoreFn
import Clean.Circuit.Basic
import Std.Tactic.BVDecide.Normalize.Prop

namespace LeanVM.Guest.CoreMode.Own.level_repeats

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.EndExec

public section

theorem expFacts_eq : expFacts = expCarry.map fun c ↦ (c.1, c.2.1, none, c.2.2.2) := by
  simp [expFacts, expCarry]

/-- **Its exponent facts** (`expOk_of_carry`). -/
theorem expFacts_ok : ∀ c ∈ expFacts, ExpOk c := by
  intro c hc
  rw [expFacts_eq] at hc
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
  exact expOk_of_carry (FnReg.expCarry_of_level_repeats _ hc')

/-- **Its semantic contracts' obligations** (`lrp_semAt`, `lrpLoop_semAt`), with the level's marks at its instances
(`lmQ_all`). -/
theorem semFns_ok : ∀ c ∈ semFns, SemFnOk c := by
  intro c hc
  simp only [semFns, List.mem_cons, List.not_mem_nil, or_false] at hc
  have hs : FnReg.semOf (fn_idx% «level_repeats») = some lrpSem ∧
      FnReg.semOf (fn_idx% «level_repeats_loop0») = some lrpLoopSem :=
    ⟨semOf_of_mem (FnReg.sems_of_level_repeats _ (by simp [sems])),
      semOf_of_mem (FnReg.sems_of_level_repeats _ (by simp [sems]))⟩
  rcases hc with rfl | rfl
  · intro r hr I hI σ bufs kids hIt Cf hfind hsm hxpre hxpost _ σ' hag _ hB
    exact lrp_semAt (lmQ_all hr I hI) hIt hfind (by rw [hsm]; exact hs.1) (by rw [hsm]; exact hs.2) hxpre hxpost
      hag hB.holds
  · intro r hr I hI σ bufs kids hIt Cf hfind hsm hxpre hxpost _ σ' hag hvg hB
    exact lrpLoop_semAt hr (lmQ_all hr I hI) hIt hfind (by rw [hsm]; exact hs.2)
      (by rw [CoreMode.vgK, Program.id_of_find? hfind]; rfl) hxpre hxpost hag hvg hB.holds

end

end LeanVM.Guest.CoreMode.Own.level_repeats

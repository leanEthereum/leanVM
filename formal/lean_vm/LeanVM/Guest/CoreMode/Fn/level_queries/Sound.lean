/-
  LeanVM.Guest.CoreMode.Fn.level_queries.Sound

  `level_queries`' own routing facts, sound (`CoreMode/FnReg.lean`): its semantic contracts' obligations (`lq_semAt`).
-/

module

public import LeanVM.Guest.CoreMode.Fn.level_queries.Data
import LeanVM.Guest.CoreMode.Fn.level_queries.SemAt
import LeanVM.Guest.CoreMode.Fam.SemReg
public import LeanVM.Guest.EndExecCoreFn
import Clean.Circuit.Basic
import Std.Tactic.BVDecide.Normalize.Prop

namespace LeanVM.Guest.CoreMode.Own.level_queries

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.EndExec
open LeanVM.Guest.B1 (merkleCapName)
open LeanVM.Guest.B1.Whir

public section

/-- What the registry says of a row's function and callees (`semsBits`): no contract of its own, of its cap check or
of its final level's check; its `opening_queries` callee a specialization's. -/
theorem lq_rows : ∀ e ∈ lqTable, semsBits.testBit e.1 = false ∧
    semsBits.testBit (merkleCapName e.2.2.2.2.2.2.1) = false ∧
    semsBits.testBit (finalFoldsName e.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1) = false ∧
    oqName e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 (e.2.2.2.2.2.1 - e.2.2.2.2.2.2.1) ∈ B1.openingQueriesLoops.map (·.1) := by
  decide +kernel

/-- `level_repeats` is the registry's `levelRepeatsName`. -/
theorem lrp_name : levelRepeatsName = fn_idx% «level_repeats» := by decide +kernel

/-- **Its semantic contracts' obligations** (`lq_semAt`), the callees' contracts the registry's. -/
theorem semFns_ok : ∀ c ∈ semFns, SemFnOk c := by
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  intro r hr I hI σ bufs kids hIt Cf hfind hsm hxpre hxpost _ _ _ σ' hag _ hB
  have hn : ∀ f, semsBits.testBit f = false → Cf.sm f = none := fun f h ↦ by
    rw [hsm, ← Option.isNone_iff_eq_none, semOf_isNone, h]; rfl
  obtain ⟨h1, h2, h3, h4⟩ := lq_rows e he
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h4
  refine lq_semAt he hfind (hn _ h1) ?_ ?_ (hn _ h2) (hn _ h3) hxpre hxpost hB.holds
  · rw [hsm, ← hpe]
    exact semOf_of_mem (FnReg.sems_of_opening_queries _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))))
  · rw [hsm, lrp_name]
    exact semOf_of_mem (FnReg.sems_of_level_repeats _ (by simp [Own.level_repeats.sems]))

end

end LeanVM.Guest.CoreMode.Own.level_queries

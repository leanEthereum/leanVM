/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_glued.Sound

  `lean_pcs_glued`'s own routing facts, sound (`CoreMode/FnReg.lean`): its semantic contract's
  obligations and its loop's, at their honest instances.
-/

module

public import LeanVM.Guest.CoreMode.Fn.lean_pcs_glued.Data
public import LeanVM.Guest.EndExecCoreFn
import LeanVM.Guest.CoreMode.Fam.LeanPcsGluedSound
import LeanVM.Guest.CoreMode.Fam.SemReg

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_glued

open LeanVM.Guest LeanVM.Core LeanVM.Guest.EndExec

public section

/-- `lean_pcs_glued`'s contract in the registry. -/
theorem sem_glued : FnReg.semOf fn_idx% «lean_pcs_glued» = some gluedSem :=
  semOf_of_mem (FnReg.sems_of_lean_pcs_glued _ (by simp [sems]))

/-- `lean_pcs_open_loop1`'s contract in the registry. -/
theorem sem_gluedLoop : FnReg.semOf fn_idx% «lean_pcs_open_loop1» = some gluedLoopSem :=
  semOf_of_mem (FnReg.sems_of_lean_pcs_glued _ (by simp [sems]))

/-- `lean_pcs_glued`'s ghost words in the registry (`vgLoops`). -/
theorem vg_glued : FnReg.vgLoops.lookup fn_idx% «lean_pcs_glued» = some gluedVg := by decide +kernel

/-- **The semantic contracts' obligations** of `lean_pcs_glued` (`glued_semFnOk`) and of its loop
(`gluedLoop_semFnOk`). -/
theorem semFns_ok : ∀ c ∈ semFns, SemFnOk c := by
  intro c hc
  simp only [semFns, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact glued_semFnOk sem_glued vg_glued
  · exact gluedLoop_semFnOk sem_gluedLoop sem_glued

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_glued

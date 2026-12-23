/-
  LeanVM.Guest.CoreMode.Fn.pcs_glued.Sound

  `pcs_glued`'s own routing facts, sound (`CoreMode/FnReg.lean`): its semantic contract's
  obligations and its loop's, at their honest instances.
-/

module

public import LeanVM.Guest.CoreMode.Fn.pcs_glued.Data
public import LeanVM.Guest.EndExecCoreFn
import LeanVM.Guest.CoreMode.Fam.PcsGluedSound
import LeanVM.Guest.CoreMode.Fam.SemReg

namespace LeanVM.Guest.CoreMode.Own.pcs_glued

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.EndExec

public section

/-- `pcs_glued`'s contract in the registry. -/
theorem sem_glued : FnReg.semOf fn_idx% «pcs_glued» = some gluedSem :=
  semOf_of_mem (FnReg.sems_of_pcs_glued _ (by simp [sems]))

/-- `pcs_open_loop1`'s contract in the registry. -/
theorem sem_gluedLoop : FnReg.semOf fn_idx% «pcs_open_loop1» = some gluedLoopSem :=
  semOf_of_mem (FnReg.sems_of_pcs_glued _ (by simp [sems]))

/-- `pcs_glued`'s ghost words in the registry (`vgLoops`). -/
theorem vg_glued : FnReg.vgLoops.lookup fn_idx% «pcs_glued» = some gluedVg := by decide +kernel

/-- **The semantic contracts' obligations** of `pcs_glued` (`glued_semFnOk`) and of its loop
(`gluedLoop_semFnOk`). -/
theorem semFns_ok : ∀ c ∈ semFns, SemFnOk c := by
  intro c hc
  simp only [semFns, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact glued_semFnOk sem_glued vg_glued
  · exact gluedLoop_semFnOk sem_gluedLoop sem_glued

end

end LeanVM.Guest.CoreMode.Own.pcs_glued

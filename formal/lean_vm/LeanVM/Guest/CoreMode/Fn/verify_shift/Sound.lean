/-
  LeanVM.Guest.CoreMode.Fn.verify_shift.Sound

  `verify_shift`'s own routing facts and family, sound (`CoreMode/FnReg.lean`): its family, its and its loop's semantic
  contracts' obligations, given its table height at its instances (`EndExec.VshQAll`).
-/

module

public import LeanVM.Guest.CoreMode.Fn.verify_shift.Data
public import LeanVM.Guest.CoreMode.Fn.verify_shift.Fam
public import LeanVM.Guest.EndExecCoreFn
public import LeanVM.Guest.CoreMode.Fn.verify_shift.ResSt
import LeanVM.Guest.CoreMode.Fn.verify_shift.Sem
import LeanVM.Guest.CoreMode.Fn.verify_sub.Calls

namespace LeanVM.Guest.CoreMode.Own.verify_shift

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.EndExec

public section

/-- **Its family** (`vshQC_inst`), given its table height at its instances (`VshQAll`, from `verify_sub`). -/
theorem fams_ok_of (hQ : VshQAll) : ∀ c ∈ fams, OwnOk c := by
  simp only [fams, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  exact fun hr I hI σ bufs kids ht fn hf x h ↦ vshQC_inst hQ hr hI ht hf x h

/-- **Its and its loop's semantic contracts' obligations** (`vsh_semFnOk_of`, `vshLoop_semFnOk`), given its table
height at its instances (`VshQAll`). -/
theorem semFns_ok_of (hQ : VshQAll) : ∀ c ∈ semFns, SemFnOk c := by
  simp only [semFns, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨vsh_semFnOk_of hQ, vshLoop_semFnOk⟩

/-- **Its family**, its table height from `verify_sub` (`vshQ_all`). -/
theorem fams_ok : ∀ c ∈ fams, OwnOk c := fams_ok_of vshQ_all

/-- **Its semantic contracts' obligations**, its table height from `verify_sub` (`vshQ_all`). -/
theorem semFns_ok : ∀ c ∈ semFns, SemFnOk c := semFns_ok_of vshQ_all

end

end LeanVM.Guest.CoreMode.Own.verify_shift

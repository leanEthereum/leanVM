/-
  LeanVM.Guest.CoreMode.Fn.shift_round.Sound

  `shift_round`'s own routing facts, sound (`CoreMode/FnReg.lean`): its semantic contract's obligations.
-/

module

public import LeanVM.Guest.CoreMode.Fn.shift_round.Data
public import LeanVM.Guest.EndExecCoreFn
import LeanVM.Guest.CoreMode.Fn.shift_round.Sem

namespace LeanVM.Guest.CoreMode.Own.shift_round

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.EndExec

public section

/-- **Its semantic contract's obligations** (`sr_semAt`). -/
theorem semFns_ok : ∀ c ∈ semFns, SemFnOk c := by
  simp only [semFns, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  exact sr_semFnOk

end

end LeanVM.Guest.CoreMode.Own.shift_round

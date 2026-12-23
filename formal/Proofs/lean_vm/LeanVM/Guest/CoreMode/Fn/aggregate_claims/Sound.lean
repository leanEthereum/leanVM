/-
  LeanVM.Guest.CoreMode.Fn.aggregate_claims.Sound

  `aggregate_claims`' own routing facts, sound (`CoreMode/FnReg.lean`): its exponent fact, carried down from its
  callers (`EndExec.expOk_of_carry`).
-/

module

import LeanVM.Guest.CoreMode.Fam.ResExpC
public import LeanVM.Guest.CoreMode.Fn.aggregate_claims.Data
public import LeanVM.Guest.EndExecCoreFn

/-!
# `aggregate_claims`: its routing facts

`expFacts_ok`: the exponent fact of `Data` holds at every honest instance.
-/

namespace LeanVM.Guest.CoreMode.Own.aggregate_claims

open LeanVM.Core LeanVM.Guest LeanVM.Guest.EndExec

public section

/-- **Its exponent fact** (`expOk_of_carry`). -/
theorem expFacts_ok : ∀ c ∈ expFacts, ExpOk c := by
  intro c hc
  simp only [expFacts, List.mem_singleton] at hc
  subst hc
  exact expOk_of_carry (c := (_, _, 0, _)) (FnReg.expCarry_of_aggregate_claims _ (by simp [expCarry]))

end

end LeanVM.Guest.CoreMode.Own.aggregate_claims

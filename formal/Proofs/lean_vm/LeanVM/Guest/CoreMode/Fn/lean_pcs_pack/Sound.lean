/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_pack.Sound

  `lean_pcs_pack`'s own routing facts, sound (`CoreMode/FnReg.lean`): its semantic contract's obligations
  (`pack_semFnOk`) and its exponent fact, carried down from its caller (`EndExec.expOk_of_carry`).
-/

module

import LeanVM.Guest.CoreMode.Fam.ResExpC
import LeanVM.Guest.CoreMode.Fn.lean_pcs_pack.Sem
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_pack.Data
public import LeanVM.Guest.EndExecCoreFn

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_pack

open LeanVM.Guest LeanVM.Core LeanVM.Guest.EndExec

public section

/-- **Its semantic contract's obligations hold** (`pack_semFnOk`). -/
theorem semFns_ok : ∀ c ∈ semFns, SemFnOk c := pack_semFnOk

theorem expFacts_eq : expFacts = expCarry.map fun c ↦ (c.1, c.2.1, none, c.2.2.2) := rfl

/-- **Its exponent fact** (`expOk_of_carry`). -/
theorem expFacts_ok : ∀ c ∈ expFacts, ExpOk c := by
  intro c hc
  rw [expFacts_eq] at hc
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
  exact expOk_of_carry (FnReg.expCarry_of_lean_pcs_pack _ hc')

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_pack

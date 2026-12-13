/-
  Guest.Functions.Place.ArmK

  The arms' kernel checks (`armGrpOk`, `bodyOkB`) as `kernel_copy` copies, and the links from a
  check of a copy to the original.
-/

module

public import Guest.Functions.Place.ArmExactDef
public import Guest.Functions.Place.ArmMuteDef
public import Guest.Functions.Place.ArmDataDefs
public import Guest.Functions.Whir.TemplatesK
public import Guest.FormsK

/-!
# The arms' checks, copied

`ArmFree*` decide `armGrpOk` over the arms' callees and `ArmDataBody*` decide `bodyOkB` over
`open_stacked`'s bodies. Their copies take the recursors in place of the matchers and of `List.all`,
`List.any`, `List.foldl`, `List.find?` and `if` (`ListK`, `FormsK`), and share the templates' copies
(`Whir.TemplatesK`).
-/

namespace LeanVM.Guest.Functions.Arm

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Functions.Whir

-- `calleeIdx` kept: `Memory.CountFast` copies it, and a module may import both copies
kernel_copy armGrpOk exLocR exRootS nwLocR lqRootS bodyOkB
  within LeanVM.Guest.Functions LeanVM.Guest.Memory keep LeanVM.Guest.Memory.calleeIdx
  replace ListK.allK_eq ListK.anyK_eq ListK.foldlK_eq ListK.findK_eq FormsK.ite_eq

@[expose] public section

/-- Group `i`'s two checks, from their copies'. -/
theorem armFree_kc {i : ℕ} {last : Bool}
    (h : armGrpOk.kc exLocR.kc exRootS.kc i last = true ∧
      armGrpOk.kc nwLocR.kc lqRootS.kc i last = true) :
    armGrpOk exLocR exRootS i last = true ∧ armGrpOk nwLocR lqRootS i last = true := by
  rwa [armGrpOk.kc_eq, exLocR.kc_eq, exRootS.kc_eq, nwLocR.kc_eq, lqRootS.kc_eq] at h

/-- `bodyOkB`, from its copy's. -/
theorem bodyOkB_kc {c : OsCfg} {b : List Stmt} (h : bodyOkB.kc c b = true) :
    bodyOkB c b = true := by
  rwa [bodyOkB.kc_eq] at h

end
end LeanVM.Guest.Functions.Arm

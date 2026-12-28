/-
  LeanVM.Guest.B1.Place.ArmK

  The arms' kernel checks (`armGrpOk`, `bodyOkB`) as `kernel_copy` copies, and the links from a
  check of a copy to the original.
-/

module

public import LeanVM.Guest.B1.Place.ArmExactDef
public import LeanVM.Guest.B1.Place.ArmMuteDef
public import LeanVM.Guest.B1.Place.ArmDataDefs
public import LeanVM.Guest.B1.Whir.TemplatesK
public import LeanVM.Guest.FormsK

/-!
# The arms' checks, copied

`ArmFree*` decide `armGrpOk` over the arms' callees and `ArmDataBody*` decide `bodyOkB` over
`open_stacked`'s bodies. Their copies take the recursors in place of the matchers and of `List.all`,
`List.any`, `List.foldl`, `List.find?` and `if` (`ListK`, `FormsK`), and share the templates' copies
(`Whir.TemplatesK`).
-/

namespace LeanVM.Guest.B1.Arm

open LeanVM.Core LeanVM.Guest LeanVM.Guest.B1.Whir

-- `calleeIdx` kept: `Memory.CountFast` copies it, and a module may import both copies
kernel_copy armGrpOk exLocR exRootS nwLocR lqRootS bodyOkB
  within LeanVM.Guest.B1 LeanVM.Guest.Memory LeanVM.Core.Memory keep LeanVM.Guest.Memory.calleeIdx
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
end LeanVM.Guest.B1.Arm

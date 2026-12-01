/-
  LeanVM.Guest.Lift.LeafOkR

  `Stmt.leafOkList` on `Stmt`'s recursor, which the kernel unfolds in fewer steps than the equation compiler's
  structural recursion, for the kernel checks of long leaf bodies.
-/

module

public import LeanVM.Guest.Memory.LiftPure

namespace LeanVM.Guest.Lift

open LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

/-- `Stmt.leafOk` on the recursor. -/
noncomputable def leafOkR (lok : Atom → Bool) : Stmt → Bool :=
  Stmt.rec (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun a ↦ atomUnplaced a && lok a) (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ false)
    (fun _ _ _ ↦ false) (fun _ _ _ _ ↦ false) (fun _ ↦ true)
    true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- `Stmt.leafOkList` on the recursor. -/
noncomputable def leafOkListR (lok : Atom → Bool) : List Stmt → Bool :=
  Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun a ↦ atomUnplaced a && lok a) (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ false)
    (fun _ _ _ ↦ false) (fun _ _ _ _ ↦ false) (fun _ ↦ true)
    true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- `Stmt.leafOkArms` on the recursor. -/
noncomputable def leafOkArmsR (lok : Atom → Bool) : List (List Stmt) → Bool :=
  Stmt.rec_2 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun a ↦ atomUnplaced a && lok a) (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ false)
    (fun _ _ _ ↦ false) (fun _ _ _ _ ↦ false) (fun _ ↦ true)
    true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

theorem leafOkListR_eq (lok : Atom → Bool) (l : List Stmt) : leafOkListR lok l = Stmt.leafOkList lok l :=
  Stmt.rec_1 (motive_1 := fun s ↦ leafOkR lok s = Stmt.leafOk lok s)
    (motive_2 := fun l ↦ leafOkListR lok l = Stmt.leafOkList lok l)
    (motive_3 := fun as ↦ leafOkArmsR lok as = Stmt.leafOkArms lok as)
    (fun _ ↦ rfl)
    (fun _ z n hz hn ↦ by
      show (leafOkListR lok z && leafOkListR lok n) = (Stmt.leafOkList lok z && Stmt.leafOkList lok n)
      rw [hz, hn])
    (fun _ arms ha ↦ by
      show leafOkArmsR lok arms = Stmt.leafOkArms lok arms
      exact ha)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ ↦ rfl)
    rfl
    (fun s ss hs hss ↦ by
      show (leafOkR lok s && leafOkListR lok ss) = (Stmt.leafOk lok s && Stmt.leafOkList lok ss)
      rw [hs, hss])
    rfl
    (fun a as ha has ↦ by
      show (leafOkListR lok a && leafOkArmsR lok as) = (Stmt.leafOkList lok a && Stmt.leafOkArms lok as)
      rw [ha, has])
    l

end
end LeanVM.Guest.Lift

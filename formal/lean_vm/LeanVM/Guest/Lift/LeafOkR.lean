/-
  LeanVM.Guest.Lift.LeafOkR

  `Stmt.leafOkList` on `Stmt`'s recursor, which the kernel unfolds in fewer steps than the equation compiler's
  structural recursion, for the kernel checks of long leaf bodies, each atom tested by one function `t`
  (`atomUnplaced a && lok a` in one dispatch).
-/

module

public import LeanVM.Guest.Memory.LiftPure

namespace LeanVM.Guest.Lift

open LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- `Stmt.leafOk` on the recursor, each atom tested by `t`. -/
noncomputable def leafOkT (t : Atom → Bool) : Stmt → Bool :=
  Stmt.rec (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    t (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ false)
    (fun _ _ _ ↦ false) (fun _ _ _ _ ↦ false) (fun _ ↦ true)
    true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- `Stmt.leafOkList` on the recursor, each atom tested by `t`. -/
noncomputable def leafOkListT (t : Atom → Bool) : List Stmt → Bool :=
  Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    t (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ false)
    (fun _ _ _ ↦ false) (fun _ _ _ _ ↦ false) (fun _ ↦ true)
    true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- `Stmt.leafOkArms` on the recursor, each atom tested by `t`. -/
noncomputable def leafOkArmsT (t : Atom → Bool) : List (List Stmt) → Bool :=
  Stmt.rec_2 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    t (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ false)
    (fun _ _ _ ↦ false) (fun _ _ _ _ ↦ false) (fun _ ↦ true)
    true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- **The walk is `Stmt.leafOkList`**, for a test `t` that is `atomUnplaced a && lok a`. -/
theorem leafOkListT_eq {t lok : Atom → Bool} (ht : ∀ a, t a = (atomUnplaced a && lok a)) (l : List Stmt) :
    leafOkListT t l = Stmt.leafOkList lok l :=
  Stmt.rec_1 (motive_1 := fun s ↦ leafOkT t s = Stmt.leafOk lok s)
    (motive_2 := fun l ↦ leafOkListT t l = Stmt.leafOkList lok l)
    (motive_3 := fun as ↦ leafOkArmsT t as = Stmt.leafOkArms lok as)
    (fun a ↦ ht a)
    (fun _ z n hz hn ↦ by
      show (leafOkListT t z && leafOkListT t n) = (Stmt.leafOkList lok z && Stmt.leafOkList lok n)
      rw [hz, hn])
    (fun _ arms ha ↦ by
      show leafOkArmsT t arms = Stmt.leafOkArms lok arms
      exact ha)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ ↦ rfl)
    rfl
    (fun s ss hs hss ↦ by
      show (leafOkT t s && leafOkListT t ss) = (Stmt.leafOk lok s && Stmt.leafOkList lok ss)
      rw [hs, hss])
    rfl
    (fun a as ha has ↦ by
      show (leafOkListT t a && leafOkArmsT t as) = (Stmt.leafOkList lok a && Stmt.leafOkArms lok as)
      rw [ha, has])
    l

end
end LeanVM.Guest.Lift

/-
  LeanVM.Guest.B1.Sig.LxNb

  A block's values numbered below a bound, decided by the kernel.
-/

module

public import LeanVM.Guest.B1.Sig.Frame
public import LeanVM.Guest.B2C.KernelList

/-!
# Values below a bound, decided

`lxNbList hi ss` decides that every value of the block `ss` is numbered below `hi`, by `Stmt`'s
recursor and the kernel's native tests (`lxNbK`); `numBelow_of_lxNb` is what it gives
(`NumBelow`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.B2C

@[expose] public section

/-- `v` is a numbered value below `b`, decided. -/
def lxNbB (b : Nat) (v : V) : Bool := v == .n v.idx && decide (v.idx < b)

/-- `lxNbB` on the kernel's native tests, branched by the recursors. -/
noncomputable def lxNbK (hi : Nat) (v : V) : Bool :=
  List.rec (motive := fun _ ↦ Bool) (Bool.rec false (Nat.blt v.idx hi) (Nat.beq v.tag 0))
    (fun _ _ _ ↦ false) v.path

theorem lxNbK_eq (hi : Nat) (v : V) : lxNbK hi v = lxNbB hi v := by
  obtain ⟨p, t, i⟩ := v
  cases p with
  | cons _ _ => simp [lxNbK, lxNbB]
  | nil =>
    show Bool.rec (motive := fun _ ↦ Bool) false (Nat.blt i hi) (Nat.beq t 0) = _
    by_cases ht : t = 0
    · subst ht
      have : Nat.blt i hi = decide (i < hi) := by rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]
      simpa [lxNbB] using this
    · rw [show Nat.beq t 0 = false from Bool.eq_false_iff.mpr fun h ↦ ht (Nat.eq_of_beq_eq_true h)]
      simp [lxNbB, ht]

private theorem allR_lxNbK (hi : Nat) (vs : List V) : allR (lxNbK hi) vs = vs.all (lxNbB hi) := by
  rw [B2C.allR_eq, show lxNbK hi = lxNbB hi from funext (lxNbK_eq hi)]

/-- `(Stmt.valsList ss).all (lxNbB hi)` by `Stmt`'s recursor, each statement's values tested in
place. -/
noncomputable def lxNbList (hi : Nat) : List Stmt → Bool :=
  Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun a ↦ allR (lxNbK hi) a.vals) (fun c _ _ hz hn ↦ lxNbK hi c && hz && hn)
    (fun x _ ha ↦ lxNbK hi x && ha)
    (fun _ args rets ↦ allR (lxNbK hi) args && allR (lxNbK hi) rets)
    (fun c _ args ↦ lxNbK hi c && allR (lxNbK hi) args)
    (fun x _ args rets ↦ lxNbK hi x && allR (lxNbK hi) args && allR (lxNbK hi) rets)
    (fun vs ↦ allR (lxNbK hi) vs)
    true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

theorem lxNbList_eq (hi : Nat) (l : List Stmt) : lxNbList hi l = (Stmt.valsList l).all (lxNbB hi) :=
  Stmt.rec_1 (motive_1 := fun s ↦ Stmt.rec (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool)
      (motive_3 := fun _ ↦ Bool)
      (fun a ↦ allR (lxNbK hi) a.vals) (fun c _ _ hz hn ↦ lxNbK hi c && hz && hn)
      (fun x _ ha ↦ lxNbK hi x && ha)
      (fun _ args rets ↦ allR (lxNbK hi) args && allR (lxNbK hi) rets)
      (fun c _ args ↦ lxNbK hi c && allR (lxNbK hi) args)
      (fun x _ args rets ↦ lxNbK hi x && allR (lxNbK hi) args && allR (lxNbK hi) rets)
      (fun vs ↦ allR (lxNbK hi) vs)
      true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has) s = (Stmt.vals s).all (lxNbB hi))
    (motive_2 := fun l ↦ lxNbList hi l = (Stmt.valsList l).all (lxNbB hi))
    (motive_3 := fun as ↦ Stmt.rec_2 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool)
      (motive_3 := fun _ ↦ Bool)
      (fun a ↦ allR (lxNbK hi) a.vals) (fun c _ _ hz hn ↦ lxNbK hi c && hz && hn)
      (fun x _ ha ↦ lxNbK hi x && ha)
      (fun _ args rets ↦ allR (lxNbK hi) args && allR (lxNbK hi) rets)
      (fun c _ args ↦ lxNbK hi c && allR (lxNbK hi) args)
      (fun x _ args rets ↦ lxNbK hi x && allR (lxNbK hi) args && allR (lxNbK hi) rets)
      (fun vs ↦ allR (lxNbK hi) vs)
      true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has) as =
        (Stmt.valsArms as).all (lxNbB hi))
    (fun a ↦ by show allR (lxNbK hi) a.vals = _; rw [allR_lxNbK]; rfl)
    (fun c z n hz hn ↦ by
      show (lxNbK hi c && lxNbList hi z && lxNbList hi n) = _
      simp only [Stmt.vals, List.all_cons, List.all_append, lxNbK_eq, ← hz, ← hn, Bool.and_assoc])
    (fun x arms ha ↦ by
      show (lxNbK hi x && _) = _
      simp only [Stmt.vals, List.all_cons, lxNbK_eq, ← ha])
    (fun _ args rets ↦ by
      show (allR (lxNbK hi) args && allR (lxNbK hi) rets) = _
      simp only [Stmt.vals, List.all_append, allR_lxNbK])
    (fun c _ args ↦ by
      show (lxNbK hi c && allR (lxNbK hi) args) = _
      simp only [Stmt.vals, List.all_cons, lxNbK_eq, allR_lxNbK])
    (fun x _ args rets ↦ by
      show (lxNbK hi x && allR (lxNbK hi) args && allR (lxNbK hi) rets) = _
      simp only [Stmt.vals, List.all_cons, List.all_append, lxNbK_eq, allR_lxNbK, Bool.and_assoc])
    (fun vs ↦ by show allR (lxNbK hi) vs = _; rw [allR_lxNbK]; rfl)
    rfl
    (fun s ss hs hss ↦ by
      show (_ && lxNbList hi ss) = _
      rw [hs, hss, Stmt.valsList, List.all_append])
    rfl
    (fun a as ha has ↦ by
      show (lxNbList hi a && _) = _
      rw [ha, has, Stmt.valsArms, List.all_append])
    l

/-- **A block whose values `lxNbList` accepts has its values below the bound.** -/
theorem numBelow_of_lxNb {hi : Nat} {l : List Stmt} (h : lxNbList hi l = true) :
    NumBelow hi (Stmt.valsList l) := fun v hv => by
  have := List.all_eq_true.mp (lxNbList_eq hi l ▸ h) v hv
  simp only [lxNbB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  exact ⟨v.idx, this.2, this.1⟩

end
end LeanVM.Guest.B1.Sig

module

public import ProverAsm.Model.Gkr.Vertical.Fold
public import ProverAsm.Model.Gkr.Products.Model

/-!
# The vertical kernels meet the products model's contract

The vertical kernels as the products model calls them (`kernels`), a group written or not
(`Option Group`), and their contract `VerticalKernels.Sound` (`kernels_sound`), from `message_eq`,
`fold_eq`, `productsInto_sound` and `toRows_empty`.
-/

@[expose] public section

namespace ProverAsm.Model.Gkr.Vertical

open LeanVM.Parameters LeanVM.Prover

/-- An input of the products model: a row table or groups, with its identity runs. -/
def toInput (d : (Array E ⊕ Array (Option Group)) × List (Nat × Nat)) : Input :=
  ⟨match d.1 with
    | .inl v => .rows v
    | .inr g => .groups g, d.2⟩

/-- **The vertical kernels**, as the products model calls them. -/
def kernels : VerticalKernels where
  Grp := Option Group
  productsInto := productsInto
  message := message
  fold := fun inputs r eq ↦ let res := fold (fun t ↦ toInput (inputs t)) r eq; (res.2, res.1)
  toRows := toRows

theorem rowsOf_toInput (d : (Array E ⊕ Array (Option Group)) × List (Nat × Nat)) :
    rowsOf (toInput d) = kernels.rowsOf d.1 d.2 := by
  obtain ⟨d, ones⟩ := d
  cases d <;> rfl

/-- **The vertical kernels meet the products model's contract.** -/
theorem kernels_sound : kernels.Sound where
  productsInto := productsInto_sound
  message := fun v ones vars x hrep _ h3 ↦ message_eq v ones vars x hrep h3
  toRows_empty := toRows_empty
  fold := by
    intro inputs r vars x hin h3 t
    have key : kernels.rowsOf (inputs t).1 (inputs t).2 = rowsOf (toInput (inputs t)) :=
      (rowsOf_toInput _).symm
    have h := (hin t).1
    rw [key] at h
    have := fold_eq (fun t ↦ toInput (inputs t)) r vars x t h h3
    intro T R
    simp only [T, R, key]
    exact this

end ProverAsm.Model.Gkr.Vertical

end

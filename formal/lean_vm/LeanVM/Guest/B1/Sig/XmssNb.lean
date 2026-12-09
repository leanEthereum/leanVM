/-
  LeanVM.Guest.B1.Sig.XmssNb

  `verify_lean_xmss`'s values in `main_loop2` lie below the counter's step.
-/

module

public import LeanVM.Guest.B1.Sig.XmssNbDefs
import LeanVM.Guest.B1.Sig.XmssNb0
import LeanVM.Guest.B1.Sig.XmssNb1
import LeanVM.Guest.B1.Sig.XmssNb2
import LeanVM.Guest.B1.Sig.XmssNb3

/-!
# The check's values

`x_nb`: every value of the check is numbered below `xEndV`, the counter's step (`s5#0`), its pieces'
by kernel evaluation (`lxNbList`, `XmssNb0` to `XmssNb3`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

private theorem x_nb_piece {i : ℕ} (hi : i < 32) : NumBelow xEndV (Stmt.valsList (xP i)) := by
  interval_cases i
  exacts [x_nb_0, x_nb_1, x_nb_2, x_nb_3, x_nb_4, x_nb_5, x_nb_6, x_nb_7, x_nb_8, x_nb_9, x_nb_10,
    x_nb_11, x_nb_12, x_nb_13, x_nb_14, x_nb_15, x_nb_16, x_nb_17, x_nb_18, x_nb_19, x_nb_20,
    x_nb_21, x_nb_22, x_nb_23, x_nb_24, x_nb_25, x_nb_26, x_nb_27, x_nb_28, x_nb_29, x_nb_30, x_nb_31]

private theorem nb_flatten {hi : ℕ} : ∀ (P : List (List Stmt)), (∀ p ∈ P, NumBelow hi (Stmt.valsList p)) →
    NumBelow hi (Stmt.valsList P.flatten)
  | [], _ => NumBelow.nil hi
  | p :: P, h => by
    rw [List.flatten_cons, valsList_append]
    exact (h p (by simp)).append (nb_flatten P fun q hq => h q (by simp [hq]))

/-- **The check's values lie below `xEndV`.** -/
theorem x_nb : NumBelow xEndV (Stmt.valsList xSeg) := by
  rw [← flatten_cutAt xCuts xSeg]
  refine nb_flatten _ fun p hp => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have hl : (cutAt xCuts xSeg).length = 32 := by rw [length_cutAt]; rfl
  have := x_nb_piece (i := i) (by omega)
  rwa [xP, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this

end
end LeanVM.Guest.B1.Sig

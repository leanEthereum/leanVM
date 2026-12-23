/-
  LeanVM.Guest.CoreMode.Fn.pcs_shape.Relations

  The relations between the counts of the shape record that the leanPCS verifier's reads rest on, at
  every row of the guest's tables: one kernel check each.
-/

module

public import LeanVM.Guest.CoreMode.Fn.pcs_shape.RowDefs
import LeanVM.Guest.GuestConst

/-!
# The relations on the rows

Each is a `Bool` over the rows of a kind (`rowsOf`), decided by the kernel; `rowsAll_at` reads one
at a row. The certificates do not cite them: a residual is decided on the rows by `rowFam`.

* `relQueries`: a level's queries are at most the positions its squeezes give, `192 / depth` a word
  (`level_positions` writes that many records, `pcs_queries` opens the queries).
* `relWindows`: a level's windows are its depth less its cap's depth, in windows of `QW` levels, and
  its pair's cap depth is its cap's depth.
* `relBatches`: the queries are `RES_BATCH` times their quotient plus their remainder.
* `relMu`: before the final level, the variables left are their selector plus `PCS_MU_MIN`, and
  `n - PCS_FOLD_0 - PCS_FOLD · l`.
* `relSize`: a size has at least two levels, at most `PCS_MAX_LEVELS`, and
  `n = PCS_FOLD_0 + PCS_FOLD · (levels - 1) + yr`.
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_shape

open LeanVM.Guest

@[expose] public section

/-- Every row of a kind satisfies `p`. -/
noncomputable def rowsAll (kind : ℕ) (p : ℕ → ℕ → Bool) :
    Bool := (rowsOf kind).all fun r ↦ p r.1 r.2

/-- A level's queries against its squeezes' positions. -/
noncomputable def relQueries : Bool :=
  rowsAll 1 fun n l ↦ Nat.ble (field n l 0) (Nat.mul (Nat.div 192 (field n l 19)) (field n l 4)) &&
    Nat.ble 2 (field n l 4) && Nat.blt 0 (field n l 0)

/-- A level's windows against its depths, and its pair's cap depth. -/
noncomputable def relWindows : Bool :=
  rowsAll 1 fun n l ↦
    Nat.beq (Nat.add (field n l 20) (Nat.mul (guest_const% QW) (field n l 8))) (field n l 19) &&
      Nat.ble 1 (field n l 8) && Nat.beq (tab Data.arr_PCS_PAIR_CAP (field n l 6)) (field n l 20) &&
      Nat.ble (guest_const% PCS_CAP_MIN) (field n l 20)

/-- The queries by batches. -/
noncomputable def relBatches : Bool :=
  rowsAll 1 fun n l ↦
      Nat.beq (Nat.add (Nat.mul (guest_const% RES_BATCH) (field n l 1)) (field n l 2)) (field n l 0)

/-- The variables a level before the final one leaves. -/
noncomputable def relMu : Bool :=
  rowsAll 2 fun n l ↦ Nat.beq (field n l 10) (Nat.add (field n l 9) (guest_const% PCS_MU_MIN)) &&
    Nat.beq (Nat.add (field n l 10)
        (Nat.add (guest_const% PCS_FOLD_0) (Nat.mul (guest_const% PCS_FOLD) l))) n

/-- A size's levels and final polynomial. -/
noncomputable def relSize : Bool :=
  rowsAll 0 fun n l ↦
      Nat.ble 2 (field n l 22) && Nat.ble (field n l 22) (guest_const% PCS_MAX_LEVELS) &&
    Nat.ble 1 (field n l 23) &&
    Nat.beq (Nat.add (Nat.add (guest_const% PCS_FOLD_0)
        (Nat.mul (guest_const% PCS_FOLD) (field n l 14)))
      (field n l 23)) n

end

public section

theorem relQueries_ok : relQueries = true := by decide +kernel

theorem relWindows_ok : relWindows = true := by decide +kernel

theorem relBatches_ok : relBatches = true := by decide +kernel

theorem relMu_ok : relMu = true := by decide +kernel

theorem relSize_ok : relSize = true := by decide +kernel

/-- A check of the rows of a kind, at one of them. -/
theorem rowsAll_at {kind : ℕ} {p : ℕ → ℕ → Bool} (h : rowsAll kind p = true) {n l : ℕ}
    (hr : (n, l) ∈ rowsOf kind) : p n l = true :=
  List.all_eq_true.mp h (n, l) hr

end

end LeanVM.Guest.CoreMode.Own.pcs_shape

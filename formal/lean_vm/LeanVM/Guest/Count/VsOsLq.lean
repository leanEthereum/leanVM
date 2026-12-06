/-
  LeanVM.Guest.Count.VsOsLq

  `level_queries`' words within `wSBos` at the deployed frame sizes (`B1.OsLqBounds B2C.fs wSBos`),
  by the kernel through the lookups by index.
-/

module

public import LeanVM.Guest.Count.VsOsDefs
public import LeanVM.Guest.B1.Place.LqWords

namespace LeanVM.Guest.Count

open LeanVM.Guest.Core LeanVM.Guest.B1.Whir

@[expose] public section

/-- Every `level_queries` specialization's closed words bound (`B1.lqNB`) is within `wSBos`. -/
theorem lqBounds_ok : (lqTable.all fun e ↦ Nat.ble
    (B1.lqNB fsFast e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.1
      e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.2) (wSBos e.1)) = true := by
  decide +kernel

/-- **`level_queries`' words within `wSBos`**, at any count of distinct positions. -/
theorem osLqBounds : B1.OsLqBounds B2C.fs wSBos := fun e he ↦ by
  have h := List.all_eq_true.mp lqBounds_ok e he
  rw [fsFast_eq] at h
  exact Nat.le_of_ble_eq_true h

end
end LeanVM.Guest.Count

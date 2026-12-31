/-
  LeanVM.Guest.B1.Sig.SharedSpo

  What the leanSPHINCS check's pops share with the index's proofs: the arms of its windows.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsRef
import Mathlib.Tactic.SplitIfs

/-!
# The windows' arms

`verify_lean_sphincs` dispatches on five index windows (`spLayers`): the bottom and middle leaves'
(`32` arms each), then the top leaf's three windows' (`128`, `128` and `64`, `spTopArms`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core

@[expose] public section

/-- The index windows' arms. -/
def spWinArms (j : ℕ) : ℕ := if j < 2 then 32 else if j < 4 then 128 else 64

theorem spWinArms_le {j : ℕ} (_ : j < 5) : spWinArms j ≤ 256 := by
  unfold spWinArms
  split_ifs <;> omega

end
end LeanVM.Guest.B1.Sig

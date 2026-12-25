/-
  LeanVM.Guest.B1.Sig.XmssLinks5

  `verify_lean_xmss`'s link, pieces `22` to `26`, and its owners.
-/

module

public import LeanVM.Guest.B1.Sig.XmssLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.main_loop2.Core

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Guest.Ref

public section

theorem x_piece_22 : xPiece 22 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_23 : xPiece 23 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_24 : xPiece 24 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_25 : xPiece 25 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_26 : xPiece 26 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)

/-- The owners' numbers ascend (`Owners.lean`). -/
theorem x_ascending : ascending xMap.ent 0 = true := by
  rw [Map.ent, ← Core.flatR_eq]
  decide +kernel

/-- No two values own one name. -/
theorem x_distinct : distinct xMap.ent 0 = true :=
  distinct_of_ascending _ 0 0 x_ascending (by decide)

/-- The starting values own the starting names. -/
theorem x_pre : xMap.uses 0 xPre = some xK0 ∧ ownersAt xMap xPreOwners = true := by
  decide +kernel

end
end LeanVM.Guest.B1.Sig

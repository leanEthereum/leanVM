/-
  Guest.Functions.Sig.XmssLinks5

  `verify_lean_xmss`'s link, pieces `20` to `22`, and its owners.
-/

module

public import Guest.Functions.Sig.XmssLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import Guest.Pack.main_loop2.Core

namespace LeanVM.Guest.Functions.Sig

open LeanVM.Guest.Ref

public section

theorem x_piece_20 : xPiece 20 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_21 : xPiece 21 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_22 : xPiece 22 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)

/-- No two values own one name. -/
theorem x_distinct : distinct xMap.ent 0 = true := by
  rw [Map.ent, ← Core.flatR_eq]
  decide +kernel

/-- The starting values own the starting names. -/
theorem x_pre : xMap.uses 0 xPre = some xK0 ∧ ownersAt xMap xPreOwners = true := by
  decide +kernel

end
end LeanVM.Guest.Functions.Sig

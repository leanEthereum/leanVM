/-
  LeanVM.Guest.B1.Sig.SphincsLinks2

  `verify_lean_sphincs`'s link, pieces `8` to `10`, and its owners.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.main_loop3.Core

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest.Ref

public section

theorem sph_piece_8 : sphPiece 8 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_9 : sphPiece 9 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_10 : sphPiece 10 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)

/-- No two values own one name. -/
theorem sph_distinct : distinct sphMap.ent 0 = true := by
  rw [Map.ent, ← Core.flatR_eq]
  decide +kernel

/-- The starting values own the starting names. -/
theorem sph_pre : sphMap.uses 0 sphPre = some sphK0 ∧ ownersAt sphMap sphPreOwners = true := by
  decide +kernel

end
end LeanVM.Guest.B1.Sig

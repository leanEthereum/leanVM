/-
  LeanVM.Guest.B1.Sig.SpWotsLinks3

  `sp_wots`'s link, pieces `12` to `14`, and its owners: distinct, the parameters, the values the
  decoder reads.
-/

module

public import LeanVM.Guest.B1.Sig.SpWotsLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.sp_wots.Core

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest.Ref

public section

theorem sp_piece_12 : spPiece 12 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)
theorem sp_piece_13 : spPiece 13 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)
theorem sp_piece_14 : spPiece 14 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)

/-- No two values own one name. -/
theorem sp_distinct : distinct spMap.ent 0 = true := by
  -- the chunks joined by the recursor, not `List.flatten`'s structural recursion
  rw [Map.ent, ← Core.flatR_eq]
  decide +kernel

/-- The parameters are the reference function's, owning their names. -/
theorem sp_params : spMap.uses 0 Fn.«sp_wots».core.params = some spK0 ∧
    Tm.eqbs (Fn.«sp_wots».core.params.map spMap.h) (spWotsRef.params.map .v) = true := by
  decide +kernel

/-- The decoder's values own their names. -/
theorem sp_owners : ownersAt spMap spPositions = true := by decide +kernel

end
end LeanVM.Guest.B1.Sig

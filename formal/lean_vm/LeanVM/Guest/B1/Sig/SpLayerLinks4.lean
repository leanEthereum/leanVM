/-
  LeanVM.Guest.B1.Sig.SpLayerLinks4

  `sp_layer`'s link, pieces `16` to `18`, the last, the owners and the parameters.
-/

module

public import LeanVM.Guest.B1.Sig.SpLayerLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.sp_layer.Core

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

public section

theorem sl_piece_16 : slPiece 16 = true :=
  slPiece_of (by kernel_rfl) (by decide +kernel)
theorem sl_piece_17 : slPiece 17 = true :=
  slPiece_of (by kernel_rfl) (by decide +kernel)
theorem sl_piece_18 : slPiece 18 = true :=
  slPiece_of (by kernel_rfl) (by decide +kernel)
theorem sl_piece_last : slPieceLast = true :=
  slPieceLast_of (by kernel_rfl) (by decide +kernel)

/-- No two values own one name. -/
theorem sl_distinct : distinct slMap.ent 0 = true := by
  -- the chunks joined by the recursor, not `List.flatten`'s structural recursion
  rw [Map.ent, ← Core.flatR_eq]
  decide +kernel

/-- The parameters are the reference function's, owning their names. -/
theorem sl_params : slMap.uses 0 Fn.«sp_layer».core.params = some slK0 ∧
    Tm.eqbs (Fn.«sp_layer».core.params.map slMap.h) (spLayerRef.params.map .v) = true := by
  decide +kernel

end
end LeanVM.Guest.B1.Sig

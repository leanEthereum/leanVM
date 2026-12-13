/-
  Guest.Functions.Sig.SpLayerLinks3

  `sp_layer`'s link, the last piece, the owners and the parameters.
-/

module

public import Guest.Functions.Sig.SpLayerLinks
import Guest.Functions.Sig.Owners
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import Guest.Pack.sp_layer.Core

namespace LeanVM.Guest.Functions.Sig

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

public section

theorem sl_piece_last : slPieceLast = true :=
  slPieceLast_of (by kernel_rfl) (by decide +kernel)

/-- No two values own one name: their names' numbers ascend. -/
theorem sl_distinct : distinct slMap.ent 0 = true :=
  -- the chunks joined by the recursor, not `List.flatten`'s structural recursion
  distinct_of_ascending _ 0 0 (by rw [Map.ent, ← Core.flatR_eq]; decide +kernel) (by decide)

/-- The parameters are the reference function's, owning their names. -/
theorem sl_params : slMap.uses 0 Fn.«sp_layer».core.params = some slK0 ∧
    Tm.eqbs (Fn.«sp_layer».core.params.map slMap.h) (spLayerRef.params.map .v) = true := by
  decide +kernel

end
end LeanVM.Guest.Functions.Sig

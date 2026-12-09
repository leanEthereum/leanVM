/-
  LeanVM.Guest.B1.Sig.XmssLinksR

  `verify_lean_xmss`'s link, piece `31`, and the map's owners: distinct, the parameters.
-/

module

public import LeanVM.Guest.B1.Sig.XmssLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.main_loop2.Core

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest LeanVM.Guest.Core

public section

theorem x_piece_31 : xPiece 31 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)

/-- No two values own one name. -/
theorem x_distinct : Ref.distinct lxMap.ent 0 = true := by
  -- the chunks joined by the recursor, not `List.flatten`'s structural recursion
  rw [Ref.Map.ent, ← Core.flatR_eq]
  decide +kernel

/-- The values before the check own the parameters' names, and leave the first piece's known
values. -/
theorem x_params : lxMap.uses 0 ((List.range lxPreN).map V.n) = some (Ref.bitsOf (xKs.getD 0 [])) ∧
    Ref.Tm.eqbs (((List.range lxPreN).map V.n).map lxMap.h) (lxRef.params.map .v) = true := by
  decide +kernel

end
end LeanVM.Guest.B1.Sig

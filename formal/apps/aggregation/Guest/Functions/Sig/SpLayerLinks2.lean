/-
  Guest.Functions.Sig.SpLayerLinks2

  `sp_layer`'s link, pieces `6` to `8`.
-/

module

public import Guest.Functions.Sig.SpLayerLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import Guest.Pack.sp_layer.Core

namespace LeanVM.Guest.Functions.Sig

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

public section

theorem sl_piece_6 : slPiece 6 = true :=
  slPiece_of (by kernel_rfl) (by decide +kernel)
theorem sl_piece_7 : slPiece 7 = true :=
  slPiece_of (by kernel_rfl) (by decide +kernel)
theorem sl_piece_8 : slPiece 8 = true :=
  slPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.Functions.Sig

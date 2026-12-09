/-
  LeanVM.Guest.B1.Sig.SpLayerLinks3

  `sp_layer`'s link, pieces `12` to `15`.
-/

module

public import LeanVM.Guest.B1.Sig.SpLayerLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.sp_layer.Core

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

public section

theorem sl_piece_12 : slPiece 12 = true :=
  slPiece_of (by kernel_rfl) (by decide +kernel)
theorem sl_piece_13 : slPiece 13 = true :=
  slPiece_of (by kernel_rfl) (by decide +kernel)
theorem sl_piece_14 : slPiece 14 = true :=
  slPiece_of (by kernel_rfl) (by decide +kernel)
theorem sl_piece_15 : slPiece 15 = true :=
  slPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

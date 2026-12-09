/-
  LeanVM.Guest.B1.Sig.SpLayerLinks2

  `sp_layer`'s link, pieces `8` to `11`.
-/

module

public import LeanVM.Guest.B1.Sig.SpLayerLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.sp_layer.Core

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

public section

theorem sl_piece_8 : slPiece 8 = true :=
  slPiece_of (by kernel_rfl) (by decide +kernel)
theorem sl_piece_9 : slPiece 9 = true :=
  slPiece_of (by kernel_rfl) (by decide +kernel)
theorem sl_piece_10 : slPiece 10 = true :=
  slPiece_of (by kernel_rfl) (by decide +kernel)
theorem sl_piece_11 : slPiece 11 = true :=
  slPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

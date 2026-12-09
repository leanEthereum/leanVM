/-
  LeanVM.Guest.B1.Sig.SpLayerLinks0

  `sp_layer`'s link, pieces `0` to `3`.
-/

module

public import LeanVM.Guest.B1.Sig.SpLayerLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.sp_layer.Core

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

public section

theorem sl_piece_0 : slPiece 0 = true :=
  slPiece_of (by kernel_rfl) (by decide +kernel)
theorem sl_piece_1 : slPiece 1 = true :=
  slPiece_of (by kernel_rfl) (by decide +kernel)
theorem sl_piece_2 : slPiece 2 = true :=
  slPiece_of (by kernel_rfl) (by decide +kernel)
theorem sl_piece_3 : slPiece 3 = true :=
  slPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

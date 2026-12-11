/-
  LeanVM.Guest.B1.Sig.SpLayerLinks1

  `sp_layer`'s link, pieces `3` to `5`.
-/

module

public import LeanVM.Guest.B1.Sig.SpLayerLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.sp_layer.Core

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

public section

theorem sl_piece_3 : slPiece 3 = true :=
  slPiece_of (by kernel_rfl) (by decide +kernel)
theorem sl_piece_4 : slPiece 4 = true :=
  slPiece_of (by kernel_rfl) (by decide +kernel)
theorem sl_piece_5 : slPiece 5 = true :=
  slPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

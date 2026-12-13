/-
  Guest.Functions.Sig.SpLayerLinks1

  `sp_layer`'s link, pieces `3` to `5`.
-/

module

public import Guest.Functions.Sig.SpLayerLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import Guest.Pack.sp_layer.Core

namespace LeanVM.Guest.Functions.Sig

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

public section

theorem sl_piece_3 : slPiece 3 = true :=
  slPiece_of (by kernel_rfl) (by decide +kernel)
theorem sl_piece_4 : slPiece 4 = true :=
  slPiece_of (by kernel_rfl) (by decide +kernel)
theorem sl_piece_5 : slPiece 5 = true :=
  slPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.Functions.Sig

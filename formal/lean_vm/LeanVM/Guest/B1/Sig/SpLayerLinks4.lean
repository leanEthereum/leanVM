/-
  LeanVM.Guest.B1.Sig.SpLayerLinks4

  `sp_layer`'s link, pieces `16` and `17`, and the last.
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
theorem sl_piece_last : slPieceLast = true :=
  slPieceLast_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

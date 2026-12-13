/-
  Guest.Functions.Sig.XmssLinks3

  `verify_lean_xmss`'s link, pieces `12` to `15`.
-/

module

public import Guest.Functions.Sig.XmssLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import Guest.Pack.main_loop2.Core

namespace LeanVM.Guest.Functions.Sig

open LeanVM.Guest.Ref

public section

theorem x_piece_12 : xPiece 12 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_13 : xPiece 13 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_14 : xPiece 14 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_15 : xPiece 15 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.Functions.Sig

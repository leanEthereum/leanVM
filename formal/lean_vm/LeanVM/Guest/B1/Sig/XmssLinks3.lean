/-
  LeanVM.Guest.B1.Sig.XmssLinks3

  `verify_lean_xmss`'s link, pieces `21` to `25`.
-/

module

public import LeanVM.Guest.B1.Sig.XmssLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.main_loop2.Core

namespace LeanVM.Guest.B1.Sig

public section

theorem x_piece_21 : xPiece 21 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_22 : xPiece 22 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_23 : xPiece 23 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_24 : xPiece 24 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_25 : xPiece 25 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

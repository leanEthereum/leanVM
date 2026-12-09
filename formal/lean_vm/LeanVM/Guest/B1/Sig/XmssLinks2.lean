/-
  LeanVM.Guest.B1.Sig.XmssLinks2

  `verify_lean_xmss`'s link, pieces `14` to `20`.
-/

module

public import LeanVM.Guest.B1.Sig.XmssLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.main_loop2.Core

namespace LeanVM.Guest.B1.Sig

public section

theorem x_piece_14 : xPiece 14 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_15 : xPiece 15 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_16 : xPiece 16 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_17 : xPiece 17 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_18 : xPiece 18 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_19 : xPiece 19 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_20 : xPiece 20 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

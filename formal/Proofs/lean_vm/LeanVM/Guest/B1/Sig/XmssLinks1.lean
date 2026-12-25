/-
  LeanVM.Guest.B1.Sig.XmssLinks1

  `verify_lean_xmss`'s link, pieces `5` to `8`.
-/

module

public import LeanVM.Guest.B1.Sig.XmssLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.main_loop2.Core

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Guest.Ref

public section

theorem x_piece_5 : xPiece 5 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_6 : xPiece 6 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_7 : xPiece 7 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_8 : xPiece 8 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

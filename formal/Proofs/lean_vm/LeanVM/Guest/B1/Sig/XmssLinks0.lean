/-
  LeanVM.Guest.B1.Sig.XmssLinks0

  `verify_lean_xmss`'s link, pieces `0` to `4`.
-/

module

public import LeanVM.Guest.B1.Sig.XmssLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.main_loop2.Core

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Guest.Ref

public section

theorem x_piece_0 : xPiece 0 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_1 : xPiece 1 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_2 : xPiece 2 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_3 : xPiece 3 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_4 : xPiece 4 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

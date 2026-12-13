/-
  Guest.Functions.Sig.XmssLinks2

  `verify_lean_xmss`'s link, pieces `8` to `11`.
-/

module

public import Guest.Functions.Sig.XmssLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import Guest.Pack.main_loop2.Core

namespace LeanVM.Guest.Functions.Sig

open LeanVM.Guest.Ref

public section

theorem x_piece_8 : xPiece 8 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_9 : xPiece 9 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_10 : xPiece 10 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_11 : xPiece 11 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.Functions.Sig

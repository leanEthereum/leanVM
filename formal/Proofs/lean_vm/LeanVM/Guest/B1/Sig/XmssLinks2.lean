/-
  LeanVM.Guest.B1.Sig.XmssLinks2

  `verify_lean_xmss`'s link, pieces `9` to `12`.
-/

module

public import LeanVM.Guest.B1.Sig.XmssLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.main_loop2.Core

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Guest.Ref

public section

theorem x_piece_9 : xPiece 9 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_10 : xPiece 10 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_11 : xPiece 11 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_12 : xPiece 12 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

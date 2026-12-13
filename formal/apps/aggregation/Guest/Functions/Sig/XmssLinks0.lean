/-
  Guest.Functions.Sig.XmssLinks0

  `verify_lean_xmss`'s link, pieces `0` to `3`.
-/

module

public import Guest.Functions.Sig.XmssLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import Guest.Pack.main_loop2.Core

namespace LeanVM.Guest.Functions.Sig

open LeanVM.Guest.Ref

public section

theorem x_piece_0 : xPiece 0 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_1 : xPiece 1 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_2 : xPiece 2 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_3 : xPiece 3 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.Functions.Sig

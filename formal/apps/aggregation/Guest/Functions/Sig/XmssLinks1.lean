/-
  Guest.Functions.Sig.XmssLinks1

  `verify_lean_xmss`'s link, pieces `4` to `7`.
-/

module

public import Guest.Functions.Sig.XmssLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import Guest.Pack.main_loop2.Core

namespace LeanVM.Guest.Functions.Sig

open LeanVM.Guest.Ref

public section

theorem x_piece_4 : xPiece 4 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_5 : xPiece 5 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_6 : xPiece 6 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_7 : xPiece 7 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.Functions.Sig

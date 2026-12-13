/-
  Guest.Functions.Sig.XmssLinks4

  `verify_lean_xmss`'s link, pieces `16` to `19`.
-/

module

public import Guest.Functions.Sig.XmssLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import Guest.Pack.main_loop2.Core

namespace LeanVM.Guest.Functions.Sig

open LeanVM.Guest.Ref

public section

theorem x_piece_16 : xPiece 16 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_17 : xPiece 17 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_18 : xPiece 18 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)
theorem x_piece_19 : xPiece 19 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.Functions.Sig

/-
  LeanVM.Guest.B1.Sig.XmssLinksW4

  `verify_lean_xmss`'s link, piece `30`.
-/

module

public import LeanVM.Guest.B1.Sig.XmssLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.main_loop2.Core

namespace LeanVM.Guest.B1.Sig

public section

theorem x_piece_30 : xPiece 30 = true :=
  xPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

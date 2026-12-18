/-
  LeanVM.Guest.B1.Sig.SphincsLinks2

  `verify_lean_sphincs`'s link, pieces `6` to `8`.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.main_loop3.Core

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Guest.Ref

public section

theorem sph_piece_6 : sphPiece 6 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_7 : sphPiece 7 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_8 : sphPiece 8 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

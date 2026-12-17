/-
  LeanVM.Guest.B1.Sig.SphincsLinks1

  `verify_lean_sphincs`'s link, pieces `3` to `5`.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.main_loop3.Core

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Guest.Ref

public section

theorem sph_piece_3 : sphPiece 3 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_4 : sphPiece 4 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_5 : sphPiece 5 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

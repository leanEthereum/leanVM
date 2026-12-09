/-
  LeanVM.Guest.B1.Sig.SphincsLinks5

  `verify_sig_lean_sphincs`'s link, pieces `25` to `29`.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.verify_sig_lean_sphincs.Core

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest.Ref

public section

theorem sph_piece_25 : sphPiece 25 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_26 : sphPiece 26 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_27 : sphPiece 27 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_28 : sphPiece 28 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_29 : sphPiece 29 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

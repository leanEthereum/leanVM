/-
  LeanVM.Guest.B1.Sig.SphincsLinks2

  `verify_sig_lean_sphincs`'s link, pieces `10` to `14`.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.verify_sig_lean_sphincs.Core

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest.Ref

public section

theorem sph_piece_10 : sphPiece 10 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_11 : sphPiece 11 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_12 : sphPiece 12 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_13 : sphPiece 13 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_14 : sphPiece 14 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

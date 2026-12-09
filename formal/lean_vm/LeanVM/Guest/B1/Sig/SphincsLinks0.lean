/-
  LeanVM.Guest.B1.Sig.SphincsLinks0

  `verify_sig_lean_sphincs`'s link, pieces `0` to `4`.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.verify_sig_lean_sphincs.Core

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest.Ref

public section

theorem sph_piece_0 : sphPiece 0 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_1 : sphPiece 1 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_2 : sphPiece 2 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_3 : sphPiece 3 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_4 : sphPiece 4 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

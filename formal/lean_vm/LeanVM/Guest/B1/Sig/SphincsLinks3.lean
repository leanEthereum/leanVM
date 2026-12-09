/-
  LeanVM.Guest.B1.Sig.SphincsLinks3

  `verify_sig_lean_sphincs`'s link, pieces `15` to `19`.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.verify_sig_lean_sphincs.Core

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest.Ref

public section

theorem sph_piece_15 : sphPiece 15 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_16 : sphPiece 16 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_17 : sphPiece 17 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_18 : sphPiece 18 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_19 : sphPiece 19 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

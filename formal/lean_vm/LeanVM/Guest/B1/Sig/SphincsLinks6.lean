/-
  LeanVM.Guest.B1.Sig.SphincsLinks6

  `verify_sig_lean_sphincs`'s link, pieces `30` to `34`.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.verify_sig_lean_sphincs.Core

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest.Ref

public section

theorem sph_piece_30 : sphPiece 30 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_31 : sphPiece 31 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_32 : sphPiece 32 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_33 : sphPiece 33 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_34 : sphPiece 34 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

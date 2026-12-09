/-
  LeanVM.Guest.B1.Sig.SphincsLinks4

  `verify_sig_lean_sphincs`'s link, pieces `20` to `24`.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.verify_sig_lean_sphincs.Core

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest.Ref

public section

theorem sph_piece_20 : sphPiece 20 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_21 : sphPiece 21 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_22 : sphPiece 22 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_23 : sphPiece 23 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_24 : sphPiece 24 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

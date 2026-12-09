/-
  LeanVM.Guest.B1.Sig.SphincsLinks7

  `verify_sig_lean_sphincs`'s link, pieces `35` to `39` and the last.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.verify_sig_lean_sphincs.Core

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest.Ref

public section

theorem sph_piece_35 : sphPiece 35 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_36 : sphPiece 36 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_37 : sphPiece 37 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_38 : sphPiece 38 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_39 : sphPiece 39 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_last : sphPieceLast = true :=
  sphPieceLast_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

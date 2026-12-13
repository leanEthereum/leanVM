/-
  Guest.Functions.Sig.SphincsLinks0

  `verify_lean_sphincs`'s link, pieces `0` to `2`.
-/

module

public import Guest.Functions.Sig.SphincsLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import Guest.Pack.main_loop3.Core

namespace LeanVM.Guest.Functions.Sig

open LeanVM.Guest.Ref

public section

theorem sph_piece_0 : sphPiece 0 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_1 : sphPiece 1 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_2 : sphPiece 2 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.Functions.Sig

/-
  Guest.Functions.Sig.SphincsLinks3

  `verify_lean_sphincs`'s link, pieces `7` to `8`.
-/

module

public import Guest.Functions.Sig.SphincsLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import Guest.Pack.main_loop3.Core

namespace LeanVM.Guest.Functions.Sig

open LeanVM.Guest.Ref

public section

theorem sph_piece_7 : sphPiece 7 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_8 : sphPiece 8 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.Functions.Sig

/-
  LeanVM.Guest.B1.Sig.SphincsLinks3

  `verify_lean_sphincs`'s link, pieces `9` to `10`.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.main_loop3.Core

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Guest.Ref

public section

theorem sph_piece_9 : sphPiece 9 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)
theorem sph_piece_10 : sphPiece 10 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

/-
  Guest.Functions.Sig.SphincsLinks2

  `verify_lean_sphincs`'s link, piece `6`.
-/

module

public import Guest.Functions.Sig.SphincsLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import Guest.Pack.main_loop3.Core

namespace LeanVM.Guest.Functions.Sig

open LeanVM.Guest.Ref

public section

theorem sph_piece_6 : sphPiece 6 = true :=
  sphPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.Functions.Sig

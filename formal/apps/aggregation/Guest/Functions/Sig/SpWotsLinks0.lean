/-
  Guest.Functions.Sig.SpWotsLinks0

  `sp_wots`'s link, pieces `0` to `3`.
-/

module

public import Guest.Functions.Sig.SpWotsLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import Guest.Pack.sp_wots.Core

namespace LeanVM.Guest.Functions.Sig

public section

theorem sp_piece_0 : spPiece 0 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)
theorem sp_piece_1 : spPiece 1 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)
theorem sp_piece_2 : spPiece 2 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)
theorem sp_piece_3 : spPiece 3 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.Functions.Sig

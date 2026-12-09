/-
  LeanVM.Guest.B1.Sig.SpWotsLinks2

  `sp_wots`'s link, pieces `10` to `14`.
-/

module

public import LeanVM.Guest.B1.Sig.SpWotsLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.sp_wots.Core

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest.Ref

public section

theorem sp_piece_10 : spPiece 10 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)
theorem sp_piece_11 : spPiece 11 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)
theorem sp_piece_12 : spPiece 12 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)
theorem sp_piece_13 : spPiece 13 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)
theorem sp_piece_14 : spPiece 14 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

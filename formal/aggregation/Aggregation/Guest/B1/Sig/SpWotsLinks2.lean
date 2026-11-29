/-
  Aggregation.Guest.B1.Sig.SpWotsLinks2

  `sp_wots`'s link, pieces `8` to `11`.
-/

module

public import Aggregation.Guest.B1.Sig.SpWotsLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import Aggregation.Guest.Pack.sp_wots.Core

namespace LeanVM.Guest.B1.Sig

public section

theorem sp_piece_8 : spPiece 8 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)
theorem sp_piece_9 : spPiece 9 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)
theorem sp_piece_10 : spPiece 10 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)
theorem sp_piece_11 : spPiece 11 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

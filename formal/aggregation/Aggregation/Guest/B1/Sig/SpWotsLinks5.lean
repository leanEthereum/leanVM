/-
  Aggregation.Guest.B1.Sig.SpWotsLinks5

  `sp_wots`'s link, pieces `18` to `21` and the last.
-/

module

public import Aggregation.Guest.B1.Sig.SpWotsLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import Aggregation.Guest.Pack.sp_wots.Core

namespace LeanVM.Guest.B1.Sig

public section

theorem sp_piece_18 : spPiece 18 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)
theorem sp_piece_19 : spPiece 19 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)
theorem sp_piece_20 : spPiece 20 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)
theorem sp_piece_21 : spPiece 21 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)
theorem sp_piece_last : spPieceLast = true :=
  spPieceLast_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

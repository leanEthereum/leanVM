/-
  Aggregation.Guest.B1.Sig.SpWotsLinks1

  `sp_wots`'s link, pieces `4` to `7`.
-/

module

public import Aggregation.Guest.B1.Sig.SpWotsLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import Aggregation.Guest.Pack.sp_wots.Core

namespace LeanVM.Guest.B1.Sig

public section

theorem sp_piece_4 : spPiece 4 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)
theorem sp_piece_5 : spPiece 5 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)
theorem sp_piece_6 : spPiece 6 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)
theorem sp_piece_7 : spPiece 7 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

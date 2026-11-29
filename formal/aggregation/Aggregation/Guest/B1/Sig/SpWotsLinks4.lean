/-
  Aggregation.Guest.B1.Sig.SpWotsLinks4

  `sp_wots`'s link, pieces `15` to `17`.
-/

module

public import Aggregation.Guest.B1.Sig.SpWotsLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import Aggregation.Guest.Pack.sp_wots.Core

namespace LeanVM.Guest.B1.Sig

public section

theorem sp_piece_15 : spPiece 15 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)
theorem sp_piece_16 : spPiece 16 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)
theorem sp_piece_17 : spPiece 17 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

/-
  LeanVM.Guest.B1.Sig.SpWotsLinks1

  `sp_wots`'s link, pieces `5` to `9`.
-/

module

public import LeanVM.Guest.B1.Sig.SpWotsLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.sp_wots.Core

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest.Ref

public section

theorem sp_piece_5 : spPiece 5 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)
theorem sp_piece_6 : spPiece 6 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)
theorem sp_piece_7 : spPiece 7 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)
theorem sp_piece_8 : spPiece 8 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)
theorem sp_piece_9 : spPiece 9 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

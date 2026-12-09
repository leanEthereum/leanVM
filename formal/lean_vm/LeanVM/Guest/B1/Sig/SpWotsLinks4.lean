/-
  LeanVM.Guest.B1.Sig.SpWotsLinks4

  `sp_wots`'s link, pieces `20` to `23` and the last.
-/

module

public import LeanVM.Guest.B1.Sig.SpWotsLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.sp_wots.Core

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest.Ref

public section

theorem sp_piece_20 : spPiece 20 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)
theorem sp_piece_21 : spPiece 21 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)
theorem sp_piece_22 : spPiece 22 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)
theorem sp_piece_23 : spPiece 23 = true :=
  spPiece_of (by kernel_rfl) (by decide +kernel)
theorem sp_piece_last : spPieceLast = true :=
  spPieceLast_of (by kernel_rfl) (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

/-
  LeanVM.Guest.B1.Sig.XmssNb0

  `verify_lean_xmss`'s values below the counter's step, pieces `0` to `25`.
-/

module

public import LeanVM.Guest.B1.Sig.XmssNbDefs
import LeanVM.Guest.B1.Sig.LxNb
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.main_loop2.Core

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest LeanVM.Guest.Core

public section

theorem x_nb_0 : NumBelow xEndV (Stmt.valsList (xP 0)) := numBelow_of_lxNb (by decide +kernel)
theorem x_nb_1 : NumBelow xEndV (Stmt.valsList (xP 1)) := numBelow_of_lxNb (by decide +kernel)
theorem x_nb_2 : NumBelow xEndV (Stmt.valsList (xP 2)) := numBelow_of_lxNb (by decide +kernel)
theorem x_nb_3 : NumBelow xEndV (Stmt.valsList (xP 3)) := numBelow_of_lxNb (by decide +kernel)
theorem x_nb_4 : NumBelow xEndV (Stmt.valsList (xP 4)) := numBelow_of_lxNb (by decide +kernel)
theorem x_nb_5 : NumBelow xEndV (Stmt.valsList (xP 5)) := numBelow_of_lxNb (by decide +kernel)
theorem x_nb_6 : NumBelow xEndV (Stmt.valsList (xP 6)) := numBelow_of_lxNb (by decide +kernel)
theorem x_nb_7 : NumBelow xEndV (Stmt.valsList (xP 7)) := numBelow_of_lxNb (by decide +kernel)
theorem x_nb_8 : NumBelow xEndV (Stmt.valsList (xP 8)) := numBelow_of_lxNb (by decide +kernel)
theorem x_nb_9 : NumBelow xEndV (Stmt.valsList (xP 9)) := numBelow_of_lxNb (by decide +kernel)
theorem x_nb_10 : NumBelow xEndV (Stmt.valsList (xP 10)) := numBelow_of_lxNb (by decide +kernel)
theorem x_nb_11 : NumBelow xEndV (Stmt.valsList (xP 11)) := numBelow_of_lxNb (by decide +kernel)
theorem x_nb_12 : NumBelow xEndV (Stmt.valsList (xP 12)) := numBelow_of_lxNb (by decide +kernel)
theorem x_nb_13 : NumBelow xEndV (Stmt.valsList (xP 13)) := numBelow_of_lxNb (by decide +kernel)
theorem x_nb_14 : NumBelow xEndV (Stmt.valsList (xP 14)) := numBelow_of_lxNb (by decide +kernel)
theorem x_nb_15 : NumBelow xEndV (Stmt.valsList (xP 15)) := numBelow_of_lxNb (by decide +kernel)
theorem x_nb_16 : NumBelow xEndV (Stmt.valsList (xP 16)) := numBelow_of_lxNb (by decide +kernel)
theorem x_nb_17 : NumBelow xEndV (Stmt.valsList (xP 17)) := numBelow_of_lxNb (by decide +kernel)
theorem x_nb_18 : NumBelow xEndV (Stmt.valsList (xP 18)) := numBelow_of_lxNb (by decide +kernel)
theorem x_nb_19 : NumBelow xEndV (Stmt.valsList (xP 19)) := numBelow_of_lxNb (by decide +kernel)
theorem x_nb_20 : NumBelow xEndV (Stmt.valsList (xP 20)) := numBelow_of_lxNb (by decide +kernel)
theorem x_nb_21 : NumBelow xEndV (Stmt.valsList (xP 21)) := numBelow_of_lxNb (by decide +kernel)
theorem x_nb_22 : NumBelow xEndV (Stmt.valsList (xP 22)) := numBelow_of_lxNb (by decide +kernel)
theorem x_nb_23 : NumBelow xEndV (Stmt.valsList (xP 23)) := numBelow_of_lxNb (by decide +kernel)
theorem x_nb_24 : NumBelow xEndV (Stmt.valsList (xP 24)) := numBelow_of_lxNb (by decide +kernel)
theorem x_nb_25 : NumBelow xEndV (Stmt.valsList (xP 25)) := numBelow_of_lxNb (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

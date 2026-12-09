/-
  LeanVM.Guest.B1.Sig.XmssNb1

  `verify_lean_xmss`'s values below the counter's step, pieces `26` to `27`.
-/

module

public import LeanVM.Guest.B1.Sig.XmssNbDefs
import LeanVM.Guest.B1.Sig.LxNb
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.main_loop2.Core

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest LeanVM.Guest.Core

public section

theorem x_nb_26 : NumBelow xEndV (Stmt.valsList (xP 26)) := numBelow_of_lxNb (by decide +kernel)
theorem x_nb_27 : NumBelow xEndV (Stmt.valsList (xP 27)) := numBelow_of_lxNb (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

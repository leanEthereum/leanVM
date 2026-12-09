/-
  LeanVM.Guest.B1.Sig.XmssNb2

  `verify_lean_xmss`'s values below the counter's step, pieces `28` to `29`.
-/

module

public import LeanVM.Guest.B1.Sig.XmssNbDefs
import LeanVM.Guest.B1.Sig.LxNb
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.main_loop2.Core

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest LeanVM.Guest.Core

public section

theorem x_nb_28 : NumBelow xEndV (Stmt.valsList (xP 28)) := numBelow_of_lxNb (by decide +kernel)
theorem x_nb_29 : NumBelow xEndV (Stmt.valsList (xP 29)) := numBelow_of_lxNb (by decide +kernel)

end
end LeanVM.Guest.B1.Sig

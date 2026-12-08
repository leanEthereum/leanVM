/-
  LeanVM.Guest.B1.Sig.XmssPopsW

  `verify_lean_xmss`'s pops, the path windows: pieces `26` to `30`.
-/

module

public import LeanVM.Guest.B1.Sig.XmssPopsSpec
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.main_loop2.Core

namespace LeanVM.Guest.B1.Sig

public section

theorem x_pops_26 : xPopsOk 26 = true := by decide +kernel
theorem x_pops_27 : xPopsOk 27 = true := by decide +kernel
theorem x_pops_28 : xPopsOk 28 = true := by decide +kernel
theorem x_pops_29 : xPopsOk 29 = true := by decide +kernel
theorem x_pops_30 : xPopsOk 30 = true := by decide +kernel

end
end LeanVM.Guest.B1.Sig

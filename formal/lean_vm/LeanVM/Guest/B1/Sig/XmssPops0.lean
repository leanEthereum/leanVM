/-
  LeanVM.Guest.B1.Sig.XmssPops0

  `verify_lean_xmss`'s pops, the prologue, the digit groups, the leaf and the root: pieces `0` to `25` and `31`.
-/

module

public import LeanVM.Guest.B1.Sig.XmssPopsSpec
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.main_loop2.Core

namespace LeanVM.Guest.B1.Sig

public section

theorem x_pops_0 : xPopsOk 0 = true := by decide +kernel
theorem x_pops_1 : xPopsOk 1 = true := by decide +kernel
theorem x_pops_2 : xPopsOk 2 = true := by decide +kernel
theorem x_pops_3 : xPopsOk 3 = true := by decide +kernel
theorem x_pops_4 : xPopsOk 4 = true := by decide +kernel
theorem x_pops_5 : xPopsOk 5 = true := by decide +kernel
theorem x_pops_6 : xPopsOk 6 = true := by decide +kernel
theorem x_pops_7 : xPopsOk 7 = true := by decide +kernel
theorem x_pops_8 : xPopsOk 8 = true := by decide +kernel
theorem x_pops_9 : xPopsOk 9 = true := by decide +kernel
theorem x_pops_10 : xPopsOk 10 = true := by decide +kernel
theorem x_pops_11 : xPopsOk 11 = true := by decide +kernel
theorem x_pops_12 : xPopsOk 12 = true := by decide +kernel
theorem x_pops_13 : xPopsOk 13 = true := by decide +kernel
theorem x_pops_14 : xPopsOk 14 = true := by decide +kernel
theorem x_pops_15 : xPopsOk 15 = true := by decide +kernel
theorem x_pops_16 : xPopsOk 16 = true := by decide +kernel
theorem x_pops_17 : xPopsOk 17 = true := by decide +kernel
theorem x_pops_18 : xPopsOk 18 = true := by decide +kernel
theorem x_pops_19 : xPopsOk 19 = true := by decide +kernel
theorem x_pops_20 : xPopsOk 20 = true := by decide +kernel
theorem x_pops_21 : xPopsOk 21 = true := by decide +kernel
theorem x_pops_22 : xPopsOk 22 = true := by decide +kernel
theorem x_pops_23 : xPopsOk 23 = true := by decide +kernel
theorem x_pops_24 : xPopsOk 24 = true := by decide +kernel
theorem x_pops_25 : xPopsOk 25 = true := by decide +kernel
theorem x_pops_31 : xPopsOk 31 = true := by decide +kernel

end
end LeanVM.Guest.B1.Sig

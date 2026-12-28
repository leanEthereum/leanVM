/-
  LeanVM.Guest.B1.Sig.PlacedZeroK.NmX0

  `PlacedNamed`'s pass over `main_loop3`'s chunks `0` to `14`, by the kernel.
-/

module

public import LeanVM.Guest.B1.Sig.PlacedZeroK.NmPass

/-!
# `main_loop3`'s chunks `0` to `14`, checked

Each theorem is one chunk's pass, from the named bad values before it to those after it (`NmPass`).
-/

namespace LeanVM.Guest.B1.Sig.PlacedZero

open LeanVM.Core LeanVM.Guest

@[expose] public section

theorem nmx_0 : nmL (bmOf (fn_idx% «main_loop3»)) (xN 0) (xCs.getD 0 []) = (true, some (xN 1)) := by
  decide +kernel

theorem nmx_1 : nmL (bmOf (fn_idx% «main_loop3»)) (xN 1) (xCs.getD 1 []) = (true, some (xN 2)) := by
  decide +kernel

theorem nmx_2 : nmL (bmOf (fn_idx% «main_loop3»)) (xN 2) (xCs.getD 2 []) = (true, some (xN 3)) := by
  decide +kernel

theorem nmx_3 : nmL (bmOf (fn_idx% «main_loop3»)) (xN 3) (xCs.getD 3 []) = (true, some (xN 4)) := by
  decide +kernel

theorem nmx_4 : nmL (bmOf (fn_idx% «main_loop3»)) (xN 4) (xCs.getD 4 []) = (true, some (xN 5)) := by
  decide +kernel

theorem nmx_5 : nmL (bmOf (fn_idx% «main_loop3»)) (xN 5) (xCs.getD 5 []) = (true, some (xN 6)) := by
  decide +kernel

theorem nmx_6 : nmL (bmOf (fn_idx% «main_loop3»)) (xN 6) (xCs.getD 6 []) = (true, some (xN 7)) := by
  decide +kernel

theorem nmx_7 : nmL (bmOf (fn_idx% «main_loop3»)) (xN 7) (xCs.getD 7 []) = (true, some (xN 8)) := by
  decide +kernel

theorem nmx_8 : nmL (bmOf (fn_idx% «main_loop3»)) (xN 8) (xCs.getD 8 []) = (true, some (xN 9)) := by
  decide +kernel

theorem nmx_9 : nmL (bmOf (fn_idx% «main_loop3»)) (xN 9) (xCs.getD 9 []) = (true, some (xN 10)) := by
  decide +kernel

theorem nmx_10 : nmL (bmOf (fn_idx% «main_loop3»)) (xN 10) (xCs.getD 10 []) = (true, some (xN 11)) := by
  decide +kernel

theorem nmx_11 : nmL (bmOf (fn_idx% «main_loop3»)) (xN 11) (xCs.getD 11 []) = (true, some (xN 12)) := by
  decide +kernel

theorem nmx_12 : nmL (bmOf (fn_idx% «main_loop3»)) (xN 12) (xCs.getD 12 []) = (true, some (xN 13)) := by
  decide +kernel

theorem nmx_13 : nmL (bmOf (fn_idx% «main_loop3»)) (xN 13) (xCs.getD 13 []) = (true, some (xN 14)) := by
  decide +kernel

theorem nmx_14 : nmL (bmOf (fn_idx% «main_loop3»)) (xN 14) (xCs.getD 14 []) = (true, some (xN 15)) := by
  decide +kernel

end

end LeanVM.Guest.B1.Sig.PlacedZero

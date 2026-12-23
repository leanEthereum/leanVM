/-
  LeanVM.Guest.B1.Sig.PlacedZeroK.NmX1

  `PlacedNamed`'s pass over `main_loop2`'s chunks `15` to `29` and its last block, by the kernel.
-/

module

public import LeanVM.Guest.B1.Sig.PlacedZeroK.NmPass

/-!
# `main_loop2`'s other chunks, checked

Each theorem is one chunk's pass, from the named bad values before it to those after it (`NmPass`).
-/

namespace LeanVM.Guest.B1.Sig.PlacedZero

open LeanVM.Core LeanVM.Guest

@[expose] public section

theorem nmx_15 : nmL (bmOf (fn_idx% «main_loop2»)) (xN 15) (xCs.getD 15 []) = (true, some (xN 16)) := by
  decide +kernel

theorem nmx_16 : nmL (bmOf (fn_idx% «main_loop2»)) (xN 16) (xCs.getD 16 []) = (true, some (xN 17)) := by
  decide +kernel

theorem nmx_17 : nmL (bmOf (fn_idx% «main_loop2»)) (xN 17) (xCs.getD 17 []) = (true, some (xN 18)) := by
  decide +kernel

theorem nmx_18 : nmL (bmOf (fn_idx% «main_loop2»)) (xN 18) (xCs.getD 18 []) = (true, some (xN 19)) := by
  decide +kernel

theorem nmx_19 : nmL (bmOf (fn_idx% «main_loop2»)) (xN 19) (xCs.getD 19 []) = (true, some (xN 20)) := by
  decide +kernel

theorem nmx_20 : nmL (bmOf (fn_idx% «main_loop2»)) (xN 20) (xCs.getD 20 []) = (true, some (xN 21)) := by
  decide +kernel

theorem nmx_21 : nmL (bmOf (fn_idx% «main_loop2»)) (xN 21) (xCs.getD 21 []) = (true, some (xN 22)) := by
  decide +kernel

theorem nmx_22 : nmL (bmOf (fn_idx% «main_loop2»)) (xN 22) (xCs.getD 22 []) = (true, some (xN 23)) := by
  decide +kernel

theorem nmx_23 : nmL (bmOf (fn_idx% «main_loop2»)) (xN 23) (xCs.getD 23 []) = (true, some (xN 24)) := by
  decide +kernel

theorem nmx_24 : nmL (bmOf (fn_idx% «main_loop2»)) (xN 24) (xCs.getD 24 []) = (true, some (xN 25)) := by
  decide +kernel

theorem nmx_25 : nmL (bmOf (fn_idx% «main_loop2»)) (xN 25) (xCs.getD 25 []) = (true, some (xN 26)) := by
  decide +kernel

theorem nmx_26 : nmL (bmOf (fn_idx% «main_loop2»)) (xN 26) (xCs.getD 26 []) = (true, some (xN 27)) := by
  decide +kernel

theorem nmx_27 : nmL (bmOf (fn_idx% «main_loop2»)) (xN 27) (xCs.getD 27 []) = (true, some (xN 28)) := by
  decide +kernel

theorem nmx_28 : nmL (bmOf (fn_idx% «main_loop2»)) (xN 28) (xCs.getD 28 []) = (true, some (xN 29)) := by
  decide +kernel

theorem nmx_29 : nmL (bmOf (fn_idx% «main_loop2»)) (xN 29) (xCs.getD 29 []) = (true, some (xN 30)) := by
  decide +kernel

theorem nmx_last : (nmL (bmOf (fn_idx% «main_loop2»)) (xN 30) xLast).1 = true := by decide +kernel

end

end LeanVM.Guest.B1.Sig.PlacedZero

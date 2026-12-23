/-
  LeanVM.Guest.B1.Sig.PlacedZeroK.NmL

  `PlacedNamed`'s pass over `main_loop3`'s and `sp_layer`'s chunks, and the sets of their bad values, by the kernel.
-/

module

public import LeanVM.Guest.B1.Sig.PlacedZeroK.NmPass

/-!
# The chunks of `main_loop3` and `sp_layer`, checked

Each theorem is one chunk's pass, from the named bad values before it to those after it (`NmPass`).
-/

namespace LeanVM.Guest.B1.Sig.PlacedZero

open LeanVM.Core LeanVM.Guest

@[expose] public section

theorem nml_0 : nmL (bmOf (fn_idx% «main_loop3»)) (lN 0) (lCs.getD 0 []) = (true, some (lN 1)) := by
  decide +kernel

theorem nml_1 : nmL (bmOf (fn_idx% «main_loop3»)) (lN 1) (lCs.getD 1 []) = (true, some (lN 2)) := by
  decide +kernel

theorem nml_2 : nmL (bmOf (fn_idx% «main_loop3»)) (lN 2) (lCs.getD 2 []) = (true, some (lN 3)) := by
  decide +kernel

theorem nml_3 : nmL (bmOf (fn_idx% «main_loop3»)) (lN 3) (lCs.getD 3 []) = (true, some (lN 4)) := by
  decide +kernel

theorem nml_4 : nmL (bmOf (fn_idx% «main_loop3»)) (lN 4) (lCs.getD 4 []) = (true, some (lN 5)) := by
  decide +kernel

theorem nml_5 : nmL (bmOf (fn_idx% «main_loop3»)) (lN 5) (lCs.getD 5 []) = (true, some (lN 6)) := by
  decide +kernel

theorem nml_6 : nmL (bmOf (fn_idx% «main_loop3»)) (lN 6) (lCs.getD 6 []) = (true, some (lN 7)) := by
  decide +kernel

theorem nml_7 : nmL (bmOf (fn_idx% «main_loop3»)) (lN 7) (lCs.getD 7 []) = (true, some (lN 8)) := by
  decide +kernel

theorem nml_8 : nmL (bmOf (fn_idx% «main_loop3»)) (lN 8) (lCs.getD 8 []) = (true, some (lN 9)) := by
  decide +kernel

theorem nml_9 : nmL (bmOf (fn_idx% «main_loop3»)) (lN 9) (lCs.getD 9 []) = (true, some (lN 10)) := by
  decide +kernel

theorem nml_10 : nmL (bmOf (fn_idx% «main_loop3»)) (lN 10) (lCs.getD 10 []) = (true, some (lN 11)) := by
  decide +kernel

theorem nml_11 : nmL (bmOf (fn_idx% «main_loop3»)) (lN 11) (lCs.getD 11 []) = (true, some (lN 12)) := by
  decide +kernel

theorem nml_12 : nmL (bmOf (fn_idx% «main_loop3»)) (lN 12) (lCs.getD 12 []) = (true, some (lN 13)) := by
  decide +kernel

theorem nml_13 : nmL (bmOf (fn_idx% «main_loop3»)) (lN 13) (lCs.getD 13 []) = (true, some (lN 14)) := by
  decide +kernel

theorem nml_14 : nmL (bmOf (fn_idx% «main_loop3»)) (lN 14) (lCs.getD 14 []) = (true, some (lN 15)) := by
  decide +kernel

theorem nml_15 : nmL (bmOf (fn_idx% «main_loop3»)) (lN 15) (lCs.getD 15 []) = (true, some (lN 16)) := by
  decide +kernel

theorem nml_16 : nmL (bmOf (fn_idx% «main_loop3»)) (lN 16) (lCs.getD 16 []) = (true, some (lN 17)) := by
  decide +kernel

theorem nml_17 : nmL (bmOf (fn_idx% «main_loop3»)) (lN 17) (lCs.getD 17 []) = (true, some (lN 18)) := by
  decide +kernel

theorem nml_last : (nmL (bmOf (fn_idx% «main_loop3»)) (lN 18) lLast).1 = true := by decide +kernel

theorem nms_0 : nmL (bmOf (fn_idx% «sp_layer»)) (sN 0) (spCs.getD 0 []) = (true, some (sN 1)) := by
  decide +kernel

theorem nms_1 : nmL (bmOf (fn_idx% «sp_layer»)) (sN 1) (spCs.getD 1 []) = (true, some (sN 2)) := by
  decide +kernel

theorem nms_2 : nmL (bmOf (fn_idx% «sp_layer»)) (sN 2) (spCs.getD 2 []) = (true, some (sN 3)) := by
  decide +kernel

theorem nms_3 : nmL (bmOf (fn_idx% «sp_layer»)) (sN 3) (spCs.getD 3 []) = (true, some (sN 4)) := by
  decide +kernel

theorem nms_4 : nmL (bmOf (fn_idx% «sp_layer»)) (sN 4) (spCs.getD 4 []) = (true, some (sN 5)) := by
  decide +kernel

theorem nms_5 : nmL (bmOf (fn_idx% «sp_layer»)) (sN 5) (spCs.getD 5 []) = (true, some (sN 6)) := by
  decide +kernel

theorem nms_last : (nmL (bmOf (fn_idx% «sp_layer»)) (sN 6) spLast).1 = true := by decide +kernel

/-- `bmOf` holds each bad value not dead. -/
theorem bmOf_loop2 : ∀ v ∈ badNonDead (fn_idx% «main_loop2»), has (bmOf (fn_idx% «main_loop2»)) v = true := by
  decide +kernel

theorem bmOf_loop3 : ∀ v ∈ badNonDead (fn_idx% «main_loop3»), has (bmOf (fn_idx% «main_loop3»)) v = true := by
  decide +kernel

theorem bmOf_spLayer : ∀ v ∈ badNonDead (fn_idx% «sp_layer»), has (bmOf (fn_idx% «sp_layer»)) v = true := by
  decide +kernel

end

end LeanVM.Guest.B1.Sig.PlacedZero

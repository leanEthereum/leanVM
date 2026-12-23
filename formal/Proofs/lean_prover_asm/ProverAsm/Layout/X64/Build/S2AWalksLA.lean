module

public import ProverAsm.Layout.X64.Build.S2AWalksA

/-!
# `split_stack` (S2): the output loop's leaf checks (`fL`, `fR`)

Each leaf check is its own declaration, by the kernel; the family's check from its members (`all_lt_succ`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem gxL_0 : walkA (cL 0) (fL 0) = true := by
  decide +kernel
theorem gxL_1 : walkA (cL 1) (fL 1) = true := by
  decide +kernel
theorem gxL_2 : walkA (cL 2) (fL 2) = true := by
  decide +kernel
theorem gxL_3 : walkA (cL 3) (fL 3) = true := by
  decide +kernel
theorem gxL_4 : walkA (cL 4) (fL 4) = true := by
  decide +kernel
theorem gxL_5 : walkA (cL 5) (fL 5) = true := by
  decide +kernel
theorem gxL_6 : walkA (cL 6) (fL 6) = true := by
  decide +kernel
theorem gxL_7 : walkA (cL 7) (fL 7) = true := by
  decide +kernel
theorem gxL_8 : walkA (cL 8) (fL 8) = true := by
  decide +kernel
theorem gxL_9 : walkA (cL 9) (fL 9) = true := by
  decide +kernel
theorem gxL_10 : walkA (cL 10) (fL 10) = true := by
  decide +kernel
theorem gxL_11 : walkA (cL 11) (fL 11) = true := by
  decide +kernel
theorem gxL_12 : walkA (cL 12) (fL 12) = true := by
  decide +kernel
theorem gxL_13 : walkA (cL 13) (fL 13) = true := by
  decide +kernel
theorem gxL_14 : walkA (cL 14) (fL 14) = true := by
  decide +kernel
theorem gxL_15 : walkA (cL 15) (fL 15) = true := by
  decide +kernel
theorem gxL_16 : walkA (cL 16) (fL 16) = true := by
  decide +kernel
theorem gxL_17 : walkA (cL 17) (fL 17) = true := by
  decide +kernel
theorem gxL_18 : walkA (cL 18) (fL 18) = true := by
  decide +kernel
theorem gxL_19 : walkA (cL 19) (fL 19) = true := by
  decide +kernel
theorem gxL_20 : walkA (cL 20) (fL 20) = true := by
  decide +kernel
theorem gxL_21 : walkA (cL 21) (fL 21) = true := by
  decide +kernel
theorem gxL_22 : walkA (cL 22) (fL 22) = true := by
  decide +kernel
theorem gxL_23 : walkA (cL 23) (fL 23) = true := by
  decide +kernel
theorem gxL_24 : walkA (cL 24) (fL 24) = true := by
  decide +kernel
theorem gxL_25 : walkA (cL 25) (fL 25) = true := by
  decide +kernel
theorem gxL_26 : walkA (cL 26) (fL 26) = true := by
  decide +kernel
theorem gxL_27 : walkA (cL 27) (fL 27) = true := by
  decide +kernel
theorem gxL_28 : walkA (cL 28) (fL 28) = true := by
  decide +kernel
theorem gxL_29 : walkA (cL 29) (fL 29) = true := by
  decide +kernel
theorem gxL_30 : walkA (cL 30) (fL 30) = true := by
  decide +kernel
theorem gxL_31 : walkA (cL 31) (fL 31) = true := by
  decide +kernel
theorem gxL_32 : walkA (cL 32) (fL 32) = true := by
  decide +kernel
theorem gxL_33 : walkA (cL 33) (fL 33) = true := by
  decide +kernel
theorem gxL_34 : walkA (cL 34) (fL 34) = true := by
  decide +kernel
theorem gxL_35 : walkA (cL 35) (fL 35) = true := by
  decide +kernel
theorem gxR_0 : walkA (cR 0) (fR 0) = true := by
  decide +kernel
theorem gxR_1 : walkA (cR 1) (fR 1) = true := by
  decide +kernel
theorem gxR_2 : walkA (cR 2) (fR 2) = true := by
  decide +kernel
theorem gxR_3 : walkA (cR 3) (fR 3) = true := by
  decide +kernel
theorem gxR_4 : walkA (cR 4) (fR 4) = true := by
  decide +kernel
theorem gxR_5 : walkA (cR 5) (fR 5) = true := by
  decide +kernel
theorem gxR_6 : walkA (cR 6) (fR 6) = true := by
  decide +kernel
theorem gxR_7 : walkA (cR 7) (fR 7) = true := by
  decide +kernel
theorem gxR_8 : walkA (cR 8) (fR 8) = true := by
  decide +kernel
theorem gxR_9 : walkA (cR 9) (fR 9) = true := by
  decide +kernel
theorem gxR_10 : walkA (cR 10) (fR 10) = true := by
  decide +kernel
theorem gxR_11 : walkA (cR 11) (fR 11) = true := by
  decide +kernel
theorem gxR_12 : walkA (cR 12) (fR 12) = true := by
  decide +kernel
theorem gxR_13 : walkA (cR 13) (fR 13) = true := by
  decide +kernel
theorem gxR_14 : walkA (cR 14) (fR 14) = true := by
  decide +kernel
theorem gxR_15 : walkA (cR 15) (fR 15) = true := by
  decide +kernel
theorem gxR_16 : walkA (cR 16) (fR 16) = true := by
  decide +kernel
theorem gxR_17 : walkA (cR 17) (fR 17) = true := by
  decide +kernel
theorem gxR_18 : walkA (cR 18) (fR 18) = true := by
  decide +kernel
theorem gxR_19 : walkA (cR 19) (fR 19) = true := by
  decide +kernel
theorem gxR_20 : walkA (cR 20) (fR 20) = true := by
  decide +kernel
theorem gxR_21 : walkA (cR 21) (fR 21) = true := by
  decide +kernel
theorem gxR_22 : walkA (cR 22) (fR 22) = true := by
  decide +kernel
theorem gxR_23 : walkA (cR 23) (fR 23) = true := by
  decide +kernel
theorem gxR_24 : walkA (cR 24) (fR 24) = true := by
  decide +kernel
theorem gxR_25 : walkA (cR 25) (fR 25) = true := by
  decide +kernel
theorem gxR_26 : walkA (cR 26) (fR 26) = true := by
  decide +kernel
theorem gxR_27 : walkA (cR 27) (fR 27) = true := by
  decide +kernel
theorem gxR_28 : walkA (cR 28) (fR 28) = true := by
  decide +kernel
theorem gxR_29 : walkA (cR 29) (fR 29) = true := by
  decide +kernel
theorem gxR_30 : walkA (cR 30) (fR 30) = true := by
  decide +kernel
theorem gxR_31 : walkA (cR 31) (fR 31) = true := by
  decide +kernel
theorem gxR_32 : walkA (cR 32) (fR 32) = true := by
  decide +kernel
theorem gxR_33 : walkA (cR 33) (fR 33) = true := by
  decide +kernel
theorem gxR_34 : walkA (cR 34) (fR 34) = true := by
  decide +kernel
theorem gxR_35 : walkA (cR 35) fR35 = true := by
  decide +kernel

theorem gxL : ∀ k < 36, walkA (cL k) (fL k) = true := by
  refine all_lt_succ ?_ gxL_35
  refine all_lt_succ ?_ gxL_34
  refine all_lt_succ ?_ gxL_33
  refine all_lt_succ ?_ gxL_32
  refine all_lt_succ ?_ gxL_31
  refine all_lt_succ ?_ gxL_30
  refine all_lt_succ ?_ gxL_29
  refine all_lt_succ ?_ gxL_28
  refine all_lt_succ ?_ gxL_27
  refine all_lt_succ ?_ gxL_26
  refine all_lt_succ ?_ gxL_25
  refine all_lt_succ ?_ gxL_24
  refine all_lt_succ ?_ gxL_23
  refine all_lt_succ ?_ gxL_22
  refine all_lt_succ ?_ gxL_21
  refine all_lt_succ ?_ gxL_20
  refine all_lt_succ ?_ gxL_19
  refine all_lt_succ ?_ gxL_18
  refine all_lt_succ ?_ gxL_17
  refine all_lt_succ ?_ gxL_16
  refine all_lt_succ ?_ gxL_15
  refine all_lt_succ ?_ gxL_14
  refine all_lt_succ ?_ gxL_13
  refine all_lt_succ ?_ gxL_12
  refine all_lt_succ ?_ gxL_11
  refine all_lt_succ ?_ gxL_10
  refine all_lt_succ ?_ gxL_9
  refine all_lt_succ ?_ gxL_8
  refine all_lt_succ ?_ gxL_7
  refine all_lt_succ ?_ gxL_6
  refine all_lt_succ ?_ gxL_5
  refine all_lt_succ ?_ gxL_4
  refine all_lt_succ ?_ gxL_3
  refine all_lt_succ ?_ gxL_2
  refine all_lt_succ ?_ gxL_1
  refine all_lt_succ ?_ gxL_0
  exact all_lt_zero

theorem gxR : ∀ k < 35, walkA (cR k) (fR k) = true := by
  refine all_lt_succ ?_ gxR_34
  refine all_lt_succ ?_ gxR_33
  refine all_lt_succ ?_ gxR_32
  refine all_lt_succ ?_ gxR_31
  refine all_lt_succ ?_ gxR_30
  refine all_lt_succ ?_ gxR_29
  refine all_lt_succ ?_ gxR_28
  refine all_lt_succ ?_ gxR_27
  refine all_lt_succ ?_ gxR_26
  refine all_lt_succ ?_ gxR_25
  refine all_lt_succ ?_ gxR_24
  refine all_lt_succ ?_ gxR_23
  refine all_lt_succ ?_ gxR_22
  refine all_lt_succ ?_ gxR_21
  refine all_lt_succ ?_ gxR_20
  refine all_lt_succ ?_ gxR_19
  refine all_lt_succ ?_ gxR_18
  refine all_lt_succ ?_ gxR_17
  refine all_lt_succ ?_ gxR_16
  refine all_lt_succ ?_ gxR_15
  refine all_lt_succ ?_ gxR_14
  refine all_lt_succ ?_ gxR_13
  refine all_lt_succ ?_ gxR_12
  refine all_lt_succ ?_ gxR_11
  refine all_lt_succ ?_ gxR_10
  refine all_lt_succ ?_ gxR_9
  refine all_lt_succ ?_ gxR_8
  refine all_lt_succ ?_ gxR_7
  refine all_lt_succ ?_ gxR_6
  refine all_lt_succ ?_ gxR_5
  refine all_lt_succ ?_ gxR_4
  refine all_lt_succ ?_ gxR_3
  refine all_lt_succ ?_ gxR_2
  refine all_lt_succ ?_ gxR_1
  refine all_lt_succ ?_ gxR_0
  exact all_lt_zero

end

end ProverAsm.Layout.X64.Build

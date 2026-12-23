module

public import ProverAsm.Layout.X64.Build.S2AWalksA

/-!
# `split_stack` (S2): the input blocks' leaf checks (`fU`)

Each leaf check is its own declaration, by the kernel; the family's check from its members (`all_lt_succ`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem gxU_0 : walkA (cU 0) (fU 0) = true := by
  decide +kernel
theorem gxU_1 : walkA (cU 1) (fU 1) = true := by
  decide +kernel
theorem gxU_2 : walkA (cU 2) (fU 2) = true := by
  decide +kernel
theorem gxU_3 : walkA (cU 3) (fU 3) = true := by
  decide +kernel
theorem gxU_4 : walkA (cU 4) (fU 4) = true := by
  decide +kernel
theorem gxU_5 : walkA (cU 5) (fU 5) = true := by
  decide +kernel
theorem gxU_6 : walkA (cU 6) (fU 6) = true := by
  decide +kernel
theorem gxU_7 : walkA (cU 7) (fU 7) = true := by
  decide +kernel
theorem gxU_8 : walkA (cU 8) (fU 8) = true := by
  decide +kernel
theorem gxU_9 : walkA (cU 9) (fU 9) = true := by
  decide +kernel
theorem gxU_10 : walkA (cU 10) (fU 10) = true := by
  decide +kernel
theorem gxU_11 : walkA (cU 11) (fU 11) = true := by
  decide +kernel
theorem gxU_12 : walkA (cU 12) (fU 12) = true := by
  decide +kernel
theorem gxU_13 : walkA (cU 13) (fU 13) = true := by
  decide +kernel
theorem gxU_14 : walkA (cU 14) (fU 14) = true := by
  decide +kernel
theorem gxU_15 : walkA (cU 15) (fU 15) = true := by
  decide +kernel
theorem gxU_16 : walkA (cU 16) (fU 16) = true := by
  decide +kernel
theorem gxU_17 : walkA (cU 17) (fU 17) = true := by
  decide +kernel
theorem gxU_18 : walkA (cU 18) (fU 18) = true := by
  decide +kernel
theorem gxU_19 : walkA (cU 19) (fU 19) = true := by
  decide +kernel
theorem gxU_20 : walkA (cU 20) (fU 20) = true := by
  decide +kernel
theorem gxU_21 : walkA (cU 21) (fU 21) = true := by
  decide +kernel
theorem gxU_22 : walkA (cU 22) (fU 22) = true := by
  decide +kernel
theorem gxU_23 : walkA (cU 23) (fU 23) = true := by
  decide +kernel
theorem gxU_24 : walkA (cU 24) (fU 24) = true := by
  decide +kernel
theorem gxU_25 : walkA (cU 25) (fU 25) = true := by
  decide +kernel
theorem gxU_26 : walkA (cU 26) fU26 = true := by
  decide +kernel

theorem gxU : ∀ k < 26, walkA (cU k) (fU k) = true := by
  refine all_lt_succ ?_ gxU_25
  refine all_lt_succ ?_ gxU_24
  refine all_lt_succ ?_ gxU_23
  refine all_lt_succ ?_ gxU_22
  refine all_lt_succ ?_ gxU_21
  refine all_lt_succ ?_ gxU_20
  refine all_lt_succ ?_ gxU_19
  refine all_lt_succ ?_ gxU_18
  refine all_lt_succ ?_ gxU_17
  refine all_lt_succ ?_ gxU_16
  refine all_lt_succ ?_ gxU_15
  refine all_lt_succ ?_ gxU_14
  refine all_lt_succ ?_ gxU_13
  refine all_lt_succ ?_ gxU_12
  refine all_lt_succ ?_ gxU_11
  refine all_lt_succ ?_ gxU_10
  refine all_lt_succ ?_ gxU_9
  refine all_lt_succ ?_ gxU_8
  refine all_lt_succ ?_ gxU_7
  refine all_lt_succ ?_ gxU_6
  refine all_lt_succ ?_ gxU_5
  refine all_lt_succ ?_ gxU_4
  refine all_lt_succ ?_ gxU_3
  refine all_lt_succ ?_ gxU_2
  refine all_lt_succ ?_ gxU_1
  refine all_lt_succ ?_ gxU_0
  exact all_lt_zero

end

end ProverAsm.Layout.X64.Build

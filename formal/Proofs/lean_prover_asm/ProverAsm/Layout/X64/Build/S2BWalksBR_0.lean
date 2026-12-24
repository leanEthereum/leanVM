module

public import ProverAsm.Layout.X64.Build.S2BChkR

/-!
# `split_stack` (S2), its placements' scan: the pairs' `Vec` at `cB k`'s calls of `do_reserve_and_handle`

The family's members 0 to 52; its check from its members (`all_lt_succ`) is `S2BWalksBR`'s. Each member's walk
checked by the kernel for `fBR` (`walkB`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wBR_0_ok : walkB (cB (0 + 1)) fBR = true := by
  decide +kernel
theorem wBR_1_ok : walkB (cB (1 + 1)) fBR = true := by
  decide +kernel
theorem wBR_2_ok : walkB (cB (2 + 1)) fBR = true := by
  decide +kernel
theorem wBR_3_ok : walkB (cB (3 + 1)) fBR = true := by
  decide +kernel
theorem wBR_4_ok : walkB (cB (4 + 1)) fBR = true := by
  decide +kernel
theorem wBR_5_ok : walkB (cB (5 + 1)) fBR = true := by
  decide +kernel
theorem wBR_6_ok : walkB (cB (6 + 1)) fBR = true := by
  decide +kernel
theorem wBR_7_ok : walkB (cB (7 + 1)) fBR = true := by
  decide +kernel
theorem wBR_8_ok : walkB (cB (8 + 1)) fBR = true := by
  decide +kernel
theorem wBR_9_ok : walkB (cB (9 + 1)) fBR = true := by
  decide +kernel
theorem wBR_10_ok : walkB (cB (10 + 1)) fBR = true := by
  decide +kernel
theorem wBR_11_ok : walkB (cB (11 + 1)) fBR = true := by
  decide +kernel
theorem wBR_12_ok : walkB (cB (12 + 1)) fBR = true := by
  decide +kernel
theorem wBR_13_ok : walkB (cB (13 + 1)) fBR = true := by
  decide +kernel
theorem wBR_14_ok : walkB (cB (14 + 1)) fBR = true := by
  decide +kernel
theorem wBR_15_ok : walkB (cB (15 + 1)) fBR = true := by
  decide +kernel
theorem wBR_16_ok : walkB (cB (16 + 1)) fBR = true := by
  decide +kernel
theorem wBR_17_ok : walkB (cB (17 + 1)) fBR = true := by
  decide +kernel
theorem wBR_18_ok : walkB (cB (18 + 1)) fBR = true := by
  decide +kernel
theorem wBR_19_ok : walkB (cB (19 + 1)) fBR = true := by
  decide +kernel
theorem wBR_20_ok : walkB (cB (20 + 1)) fBR = true := by
  decide +kernel
theorem wBR_21_ok : walkB (cB (21 + 1)) fBR = true := by
  decide +kernel
theorem wBR_22_ok : walkB (cB (22 + 1)) fBR = true := by
  decide +kernel
theorem wBR_23_ok : walkB (cB (23 + 1)) fBR = true := by
  decide +kernel
theorem wBR_24_ok : walkB (cB (24 + 1)) fBR = true := by
  decide +kernel
theorem wBR_25_ok : walkB (cB (25 + 1)) fBR = true := by
  decide +kernel
theorem wBR_26_ok : walkB (cB (26 + 1)) fBR = true := by
  decide +kernel
theorem wBR_27_ok : walkB (cB (27 + 1)) fBR = true := by
  decide +kernel
theorem wBR_28_ok : walkB (cB (28 + 1)) fBR = true := by
  decide +kernel
theorem wBR_29_ok : walkB (cB (29 + 1)) fBR = true := by
  decide +kernel
theorem wBR_30_ok : walkB (cB (30 + 1)) fBR = true := by
  decide +kernel
theorem wBR_31_ok : walkB (cB (31 + 1)) fBR = true := by
  decide +kernel
theorem wBR_32_ok : walkB (cB (32 + 1)) fBR = true := by
  decide +kernel
theorem wBR_33_ok : walkB (cB (33 + 1)) fBR = true := by
  decide +kernel
theorem wBR_34_ok : walkB (cB (34 + 1)) fBR = true := by
  decide +kernel
theorem wBR_35_ok : walkB (cB (35 + 1)) fBR = true := by
  decide +kernel
theorem wBR_36_ok : walkB (cB (36 + 1)) fBR = true := by
  decide +kernel
theorem wBR_37_ok : walkB (cB (37 + 1)) fBR = true := by
  decide +kernel
theorem wBR_38_ok : walkB (cB (38 + 1)) fBR = true := by
  decide +kernel
theorem wBR_39_ok : walkB (cB (39 + 1)) fBR = true := by
  decide +kernel
theorem wBR_40_ok : walkB (cB (40 + 1)) fBR = true := by
  decide +kernel
theorem wBR_41_ok : walkB (cB (41 + 1)) fBR = true := by
  decide +kernel
theorem wBR_42_ok : walkB (cB (42 + 1)) fBR = true := by
  decide +kernel
theorem wBR_43_ok : walkB (cB (43 + 1)) fBR = true := by
  decide +kernel
theorem wBR_44_ok : walkB (cB (44 + 1)) fBR = true := by
  decide +kernel
theorem wBR_45_ok : walkB (cB (45 + 1)) fBR = true := by
  decide +kernel
theorem wBR_46_ok : walkB (cB (46 + 1)) fBR = true := by
  decide +kernel
theorem wBR_47_ok : walkB (cB (47 + 1)) fBR = true := by
  decide +kernel
theorem wBR_48_ok : walkB (cB (48 + 1)) fBR = true := by
  decide +kernel
theorem wBR_49_ok : walkB (cB (49 + 1)) fBR = true := by
  decide +kernel
theorem wBR_50_ok : walkB (cB (50 + 1)) fBR = true := by
  decide +kernel
theorem wBR_51_ok : walkB (cB (51 + 1)) fBR = true := by
  decide +kernel
theorem wBR_52_ok : walkB (cB (52 + 1)) fBR = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build

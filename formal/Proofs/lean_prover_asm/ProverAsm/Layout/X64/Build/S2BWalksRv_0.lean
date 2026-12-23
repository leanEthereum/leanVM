module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the growths' returns (`cRv k`)

The family's members 0 to 52; its check from its members (`all_lt_succ`) is `S2BWalksRv`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fRv` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wRv_0_ok : walkOkBG (cRv (0 + 1)) (tgtRv (0 + 1)) (fRv (0 + 1)) = true := by
  decide +kernel
theorem wRv_1_ok : walkOkBG (cRv (1 + 1)) (tgtRv (1 + 1)) (fRv (1 + 1)) = true := by
  decide +kernel
theorem wRv_2_ok : walkOkBG (cRv (2 + 1)) (tgtRv (2 + 1)) (fRv (2 + 1)) = true := by
  decide +kernel
theorem wRv_3_ok : walkOkBG (cRv (3 + 1)) (tgtRv (3 + 1)) (fRv (3 + 1)) = true := by
  decide +kernel
theorem wRv_4_ok : walkOkBG (cRv (4 + 1)) (tgtRv (4 + 1)) (fRv (4 + 1)) = true := by
  decide +kernel
theorem wRv_5_ok : walkOkBG (cRv (5 + 1)) (tgtRv (5 + 1)) (fRv (5 + 1)) = true := by
  decide +kernel
theorem wRv_6_ok : walkOkBG (cRv (6 + 1)) (tgtRv (6 + 1)) (fRv (6 + 1)) = true := by
  decide +kernel
theorem wRv_7_ok : walkOkBG (cRv (7 + 1)) (tgtRv (7 + 1)) (fRv (7 + 1)) = true := by
  decide +kernel
theorem wRv_8_ok : walkOkBG (cRv (8 + 1)) (tgtRv (8 + 1)) (fRv (8 + 1)) = true := by
  decide +kernel
theorem wRv_9_ok : walkOkBG (cRv (9 + 1)) (tgtRv (9 + 1)) (fRv (9 + 1)) = true := by
  decide +kernel
theorem wRv_10_ok : walkOkBG (cRv (10 + 1)) (tgtRv (10 + 1)) (fRv (10 + 1)) = true := by
  decide +kernel
theorem wRv_11_ok : walkOkBG (cRv (11 + 1)) (tgtRv (11 + 1)) (fRv (11 + 1)) = true := by
  decide +kernel
theorem wRv_12_ok : walkOkBG (cRv (12 + 1)) (tgtRv (12 + 1)) (fRv (12 + 1)) = true := by
  decide +kernel
theorem wRv_13_ok : walkOkBG (cRv (13 + 1)) (tgtRv (13 + 1)) (fRv (13 + 1)) = true := by
  decide +kernel
theorem wRv_14_ok : walkOkBG (cRv (14 + 1)) (tgtRv (14 + 1)) (fRv (14 + 1)) = true := by
  decide +kernel
theorem wRv_15_ok : walkOkBG (cRv (15 + 1)) (tgtRv (15 + 1)) (fRv (15 + 1)) = true := by
  decide +kernel
theorem wRv_16_ok : walkOkBG (cRv (16 + 1)) (tgtRv (16 + 1)) (fRv (16 + 1)) = true := by
  decide +kernel
theorem wRv_17_ok : walkOkBG (cRv (17 + 1)) (tgtRv (17 + 1)) (fRv (17 + 1)) = true := by
  decide +kernel
theorem wRv_18_ok : walkOkBG (cRv (18 + 1)) (tgtRv (18 + 1)) (fRv (18 + 1)) = true := by
  decide +kernel
theorem wRv_19_ok : walkOkBG (cRv (19 + 1)) (tgtRv (19 + 1)) (fRv (19 + 1)) = true := by
  decide +kernel
theorem wRv_20_ok : walkOkBG (cRv (20 + 1)) (tgtRv (20 + 1)) (fRv (20 + 1)) = true := by
  decide +kernel
theorem wRv_21_ok : walkOkBG (cRv (21 + 1)) (tgtRv (21 + 1)) (fRv (21 + 1)) = true := by
  decide +kernel
theorem wRv_22_ok : walkOkBG (cRv (22 + 1)) (tgtRv (22 + 1)) (fRv (22 + 1)) = true := by
  decide +kernel
theorem wRv_23_ok : walkOkBG (cRv (23 + 1)) (tgtRv (23 + 1)) (fRv (23 + 1)) = true := by
  decide +kernel
theorem wRv_24_ok : walkOkBG (cRv (24 + 1)) (tgtRv (24 + 1)) (fRv (24 + 1)) = true := by
  decide +kernel
theorem wRv_25_ok : walkOkBG (cRv (25 + 1)) (tgtRv (25 + 1)) (fRv (25 + 1)) = true := by
  decide +kernel
theorem wRv_26_ok : walkOkBG (cRv (26 + 1)) (tgtRv (26 + 1)) (fRv (26 + 1)) = true := by
  decide +kernel
theorem wRv_27_ok : walkOkBG (cRv (27 + 1)) (tgtRv (27 + 1)) (fRv (27 + 1)) = true := by
  decide +kernel
theorem wRv_28_ok : walkOkBG (cRv (28 + 1)) (tgtRv (28 + 1)) (fRv (28 + 1)) = true := by
  decide +kernel
theorem wRv_29_ok : walkOkBG (cRv (29 + 1)) (tgtRv (29 + 1)) (fRv (29 + 1)) = true := by
  decide +kernel
theorem wRv_30_ok : walkOkBG (cRv (30 + 1)) (tgtRv (30 + 1)) (fRv (30 + 1)) = true := by
  decide +kernel
theorem wRv_31_ok : walkOkBG (cRv (31 + 1)) (tgtRv (31 + 1)) (fRv (31 + 1)) = true := by
  decide +kernel
theorem wRv_32_ok : walkOkBG (cRv (32 + 1)) (tgtRv (32 + 1)) (fRv (32 + 1)) = true := by
  decide +kernel
theorem wRv_33_ok : walkOkBG (cRv (33 + 1)) (tgtRv (33 + 1)) (fRv (33 + 1)) = true := by
  decide +kernel
theorem wRv_34_ok : walkOkBG (cRv (34 + 1)) (tgtRv (34 + 1)) (fRv (34 + 1)) = true := by
  decide +kernel
theorem wRv_35_ok : walkOkBG (cRv (35 + 1)) (tgtRv (35 + 1)) (fRv (35 + 1)) = true := by
  decide +kernel
theorem wRv_36_ok : walkOkBG (cRv (36 + 1)) (tgtRv (36 + 1)) (fRv (36 + 1)) = true := by
  decide +kernel
theorem wRv_37_ok : walkOkBG (cRv (37 + 1)) (tgtRv (37 + 1)) (fRv (37 + 1)) = true := by
  decide +kernel
theorem wRv_38_ok : walkOkBG (cRv (38 + 1)) (tgtRv (38 + 1)) (fRv (38 + 1)) = true := by
  decide +kernel
theorem wRv_39_ok : walkOkBG (cRv (39 + 1)) (tgtRv (39 + 1)) (fRv (39 + 1)) = true := by
  decide +kernel
theorem wRv_40_ok : walkOkBG (cRv (40 + 1)) (tgtRv (40 + 1)) (fRv (40 + 1)) = true := by
  decide +kernel
theorem wRv_41_ok : walkOkBG (cRv (41 + 1)) (tgtRv (41 + 1)) (fRv (41 + 1)) = true := by
  decide +kernel
theorem wRv_42_ok : walkOkBG (cRv (42 + 1)) (tgtRv (42 + 1)) (fRv (42 + 1)) = true := by
  decide +kernel
theorem wRv_43_ok : walkOkBG (cRv (43 + 1)) (tgtRv (43 + 1)) (fRv (43 + 1)) = true := by
  decide +kernel
theorem wRv_44_ok : walkOkBG (cRv (44 + 1)) (tgtRv (44 + 1)) (fRv (44 + 1)) = true := by
  decide +kernel
theorem wRv_45_ok : walkOkBG (cRv (45 + 1)) (tgtRv (45 + 1)) (fRv (45 + 1)) = true := by
  decide +kernel
theorem wRv_46_ok : walkOkBG (cRv (46 + 1)) (tgtRv (46 + 1)) (fRv (46 + 1)) = true := by
  decide +kernel
theorem wRv_47_ok : walkOkBG (cRv (47 + 1)) (tgtRv (47 + 1)) (fRv (47 + 1)) = true := by
  decide +kernel
theorem wRv_48_ok : walkOkBG (cRv (48 + 1)) (tgtRv (48 + 1)) (fRv (48 + 1)) = true := by
  decide +kernel
theorem wRv_49_ok : walkOkBG (cRv (49 + 1)) (tgtRv (49 + 1)) (fRv (49 + 1)) = true := by
  decide +kernel
theorem wRv_50_ok : walkOkBG (cRv (50 + 1)) (tgtRv (50 + 1)) (fRv (50 + 1)) = true := by
  decide +kernel
theorem wRv_51_ok : walkOkBG (cRv (51 + 1)) (tgtRv (51 + 1)) (fRv (51 + 1)) = true := by
  decide +kernel
theorem wRv_52_ok : walkOkBG (cRv (52 + 1)) (tgtRv (52 + 1)) (fRv (52 + 1)) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build

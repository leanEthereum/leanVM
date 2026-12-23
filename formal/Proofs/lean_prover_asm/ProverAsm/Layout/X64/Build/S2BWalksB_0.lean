module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2), its placements' scan: the scan's heads after the first stacked placement (`cB k`)

The family's members 0 to 52; its check from its members (`all_lt_succ`) is `S2BWalksB`'s.

Each walk's leaves edges (`leafOkB`).

Each walk's check is its own declaration, by the kernel in the fast form
(`walkOkB_of_F`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wB_0_ok : walkOkB (cB (0 + 1)) (tgtB (0 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_1_ok : walkOkB (cB (1 + 1)) (tgtB (1 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_2_ok : walkOkB (cB (2 + 1)) (tgtB (2 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_3_ok : walkOkB (cB (3 + 1)) (tgtB (3 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_4_ok : walkOkB (cB (4 + 1)) (tgtB (4 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_5_ok : walkOkB (cB (5 + 1)) (tgtB (5 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_6_ok : walkOkB (cB (6 + 1)) (tgtB (6 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_7_ok : walkOkB (cB (7 + 1)) (tgtB (7 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_8_ok : walkOkB (cB (8 + 1)) (tgtB (8 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_9_ok : walkOkB (cB (9 + 1)) (tgtB (9 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_10_ok : walkOkB (cB (10 + 1)) (tgtB (10 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_11_ok : walkOkB (cB (11 + 1)) (tgtB (11 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_12_ok : walkOkB (cB (12 + 1)) (tgtB (12 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_13_ok : walkOkB (cB (13 + 1)) (tgtB (13 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_14_ok : walkOkB (cB (14 + 1)) (tgtB (14 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_15_ok : walkOkB (cB (15 + 1)) (tgtB (15 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_16_ok : walkOkB (cB (16 + 1)) (tgtB (16 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_17_ok : walkOkB (cB (17 + 1)) (tgtB (17 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_18_ok : walkOkB (cB (18 + 1)) (tgtB (18 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_19_ok : walkOkB (cB (19 + 1)) (tgtB (19 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_20_ok : walkOkB (cB (20 + 1)) (tgtB (20 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_21_ok : walkOkB (cB (21 + 1)) (tgtB (21 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_22_ok : walkOkB (cB (22 + 1)) (tgtB (22 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_23_ok : walkOkB (cB (23 + 1)) (tgtB (23 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_24_ok : walkOkB (cB (24 + 1)) (tgtB (24 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_25_ok : walkOkB (cB (25 + 1)) (tgtB (25 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_26_ok : walkOkB (cB (26 + 1)) (tgtB (26 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_27_ok : walkOkB (cB (27 + 1)) (tgtB (27 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_28_ok : walkOkB (cB (28 + 1)) (tgtB (28 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_29_ok : walkOkB (cB (29 + 1)) (tgtB (29 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_30_ok : walkOkB (cB (30 + 1)) (tgtB (30 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_31_ok : walkOkB (cB (31 + 1)) (tgtB (31 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_32_ok : walkOkB (cB (32 + 1)) (tgtB (32 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_33_ok : walkOkB (cB (33 + 1)) (tgtB (33 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_34_ok : walkOkB (cB (34 + 1)) (tgtB (34 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_35_ok : walkOkB (cB (35 + 1)) (tgtB (35 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_36_ok : walkOkB (cB (36 + 1)) (tgtB (36 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_37_ok : walkOkB (cB (37 + 1)) (tgtB (37 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_38_ok : walkOkB (cB (38 + 1)) (tgtB (38 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_39_ok : walkOkB (cB (39 + 1)) (tgtB (39 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_40_ok : walkOkB (cB (40 + 1)) (tgtB (40 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_41_ok : walkOkB (cB (41 + 1)) (tgtB (41 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_42_ok : walkOkB (cB (42 + 1)) (tgtB (42 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_43_ok : walkOkB (cB (43 + 1)) (tgtB (43 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_44_ok : walkOkB (cB (44 + 1)) (tgtB (44 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_45_ok : walkOkB (cB (45 + 1)) (tgtB (45 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_46_ok : walkOkB (cB (46 + 1)) (tgtB (46 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_47_ok : walkOkB (cB (47 + 1)) (tgtB (47 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_48_ok : walkOkB (cB (48 + 1)) (tgtB (48 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_49_ok : walkOkB (cB (49 + 1)) (tgtB (49 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_50_ok : walkOkB (cB (50 + 1)) (tgtB (50 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_51_ok : walkOkB (cB (51 + 1)) (tgtB (51 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_52_ok : walkOkB (cB (52 + 1)) (tgtB (52 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)

end

end ProverAsm.Layout.X64.Build

module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2), its placements' scan: the pushes (`cP k`)

The family's members 0 to 52; its check from its members (`all_lt_succ`) is `S2BWalksP`'s.

Each walk's leaves edges (`leafOkB`).

Each walk's check is its own declaration, by the kernel in the fast form
(`walkOkB_of_F`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wP_0_ok : walkOkB (cP (0 + 1)) (tgtP (0 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_1_ok : walkOkB (cP (1 + 1)) (tgtP (1 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_2_ok : walkOkB (cP (2 + 1)) (tgtP (2 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_3_ok : walkOkB (cP (3 + 1)) (tgtP (3 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_4_ok : walkOkB (cP (4 + 1)) (tgtP (4 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_5_ok : walkOkB (cP (5 + 1)) (tgtP (5 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_6_ok : walkOkB (cP (6 + 1)) (tgtP (6 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_7_ok : walkOkB (cP (7 + 1)) (tgtP (7 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_8_ok : walkOkB (cP (8 + 1)) (tgtP (8 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_9_ok : walkOkB (cP (9 + 1)) (tgtP (9 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_10_ok : walkOkB (cP (10 + 1)) (tgtP (10 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_11_ok : walkOkB (cP (11 + 1)) (tgtP (11 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_12_ok : walkOkB (cP (12 + 1)) (tgtP (12 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_13_ok : walkOkB (cP (13 + 1)) (tgtP (13 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_14_ok : walkOkB (cP (14 + 1)) (tgtP (14 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_15_ok : walkOkB (cP (15 + 1)) (tgtP (15 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_16_ok : walkOkB (cP (16 + 1)) (tgtP (16 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_17_ok : walkOkB (cP (17 + 1)) (tgtP (17 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_18_ok : walkOkB (cP (18 + 1)) (tgtP (18 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_19_ok : walkOkB (cP (19 + 1)) (tgtP (19 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_20_ok : walkOkB (cP (20 + 1)) (tgtP (20 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_21_ok : walkOkB (cP (21 + 1)) (tgtP (21 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_22_ok : walkOkB (cP (22 + 1)) (tgtP (22 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_23_ok : walkOkB (cP (23 + 1)) (tgtP (23 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_24_ok : walkOkB (cP (24 + 1)) (tgtP (24 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_25_ok : walkOkB (cP (25 + 1)) (tgtP (25 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_26_ok : walkOkB (cP (26 + 1)) (tgtP (26 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_27_ok : walkOkB (cP (27 + 1)) (tgtP (27 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_28_ok : walkOkB (cP (28 + 1)) (tgtP (28 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_29_ok : walkOkB (cP (29 + 1)) (tgtP (29 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_30_ok : walkOkB (cP (30 + 1)) (tgtP (30 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_31_ok : walkOkB (cP (31 + 1)) (tgtP (31 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_32_ok : walkOkB (cP (32 + 1)) (tgtP (32 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_33_ok : walkOkB (cP (33 + 1)) (tgtP (33 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_34_ok : walkOkB (cP (34 + 1)) (tgtP (34 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_35_ok : walkOkB (cP (35 + 1)) (tgtP (35 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_36_ok : walkOkB (cP (36 + 1)) (tgtP (36 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_37_ok : walkOkB (cP (37 + 1)) (tgtP (37 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_38_ok : walkOkB (cP (38 + 1)) (tgtP (38 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_39_ok : walkOkB (cP (39 + 1)) (tgtP (39 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_40_ok : walkOkB (cP (40 + 1)) (tgtP (40 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_41_ok : walkOkB (cP (41 + 1)) (tgtP (41 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_42_ok : walkOkB (cP (42 + 1)) (tgtP (42 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_43_ok : walkOkB (cP (43 + 1)) (tgtP (43 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_44_ok : walkOkB (cP (44 + 1)) (tgtP (44 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_45_ok : walkOkB (cP (45 + 1)) (tgtP (45 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_46_ok : walkOkB (cP (46 + 1)) (tgtP (46 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_47_ok : walkOkB (cP (47 + 1)) (tgtP (47 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_48_ok : walkOkB (cP (48 + 1)) (tgtP (48 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_49_ok : walkOkB (cP (49 + 1)) (tgtP (49 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_50_ok : walkOkB (cP (50 + 1)) (tgtP (50 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_51_ok : walkOkB (cP (51 + 1)) (tgtP (51 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_52_ok : walkOkB (cP (52 + 1)) (tgtP (52 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)

end

end ProverAsm.Layout.X64.Build

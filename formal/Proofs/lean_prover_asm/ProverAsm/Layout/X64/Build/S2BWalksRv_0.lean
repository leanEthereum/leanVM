module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2), its placements' scan: the growths' returns (`cRv k`)

The family's members 0 to 52; its check from its members (`all_lt_succ`) is `S2BWalksRv`'s.

Each walk's leaves edges (`leafOkB`).

Each walk's check is its own declaration, by the kernel in the fast form
(`walkOkB_of_F`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wRv_0_ok : walkOkB (cRv (0 + 1)) (tgtRv (0 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_1_ok : walkOkB (cRv (1 + 1)) (tgtRv (1 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_2_ok : walkOkB (cRv (2 + 1)) (tgtRv (2 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_3_ok : walkOkB (cRv (3 + 1)) (tgtRv (3 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_4_ok : walkOkB (cRv (4 + 1)) (tgtRv (4 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_5_ok : walkOkB (cRv (5 + 1)) (tgtRv (5 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_6_ok : walkOkB (cRv (6 + 1)) (tgtRv (6 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_7_ok : walkOkB (cRv (7 + 1)) (tgtRv (7 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_8_ok : walkOkB (cRv (8 + 1)) (tgtRv (8 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_9_ok : walkOkB (cRv (9 + 1)) (tgtRv (9 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_10_ok : walkOkB (cRv (10 + 1)) (tgtRv (10 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_11_ok : walkOkB (cRv (11 + 1)) (tgtRv (11 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_12_ok : walkOkB (cRv (12 + 1)) (tgtRv (12 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_13_ok : walkOkB (cRv (13 + 1)) (tgtRv (13 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_14_ok : walkOkB (cRv (14 + 1)) (tgtRv (14 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_15_ok : walkOkB (cRv (15 + 1)) (tgtRv (15 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_16_ok : walkOkB (cRv (16 + 1)) (tgtRv (16 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_17_ok : walkOkB (cRv (17 + 1)) (tgtRv (17 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_18_ok : walkOkB (cRv (18 + 1)) (tgtRv (18 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_19_ok : walkOkB (cRv (19 + 1)) (tgtRv (19 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_20_ok : walkOkB (cRv (20 + 1)) (tgtRv (20 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_21_ok : walkOkB (cRv (21 + 1)) (tgtRv (21 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_22_ok : walkOkB (cRv (22 + 1)) (tgtRv (22 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_23_ok : walkOkB (cRv (23 + 1)) (tgtRv (23 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_24_ok : walkOkB (cRv (24 + 1)) (tgtRv (24 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_25_ok : walkOkB (cRv (25 + 1)) (tgtRv (25 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_26_ok : walkOkB (cRv (26 + 1)) (tgtRv (26 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_27_ok : walkOkB (cRv (27 + 1)) (tgtRv (27 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_28_ok : walkOkB (cRv (28 + 1)) (tgtRv (28 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_29_ok : walkOkB (cRv (29 + 1)) (tgtRv (29 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_30_ok : walkOkB (cRv (30 + 1)) (tgtRv (30 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_31_ok : walkOkB (cRv (31 + 1)) (tgtRv (31 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_32_ok : walkOkB (cRv (32 + 1)) (tgtRv (32 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_33_ok : walkOkB (cRv (33 + 1)) (tgtRv (33 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_34_ok : walkOkB (cRv (34 + 1)) (tgtRv (34 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_35_ok : walkOkB (cRv (35 + 1)) (tgtRv (35 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_36_ok : walkOkB (cRv (36 + 1)) (tgtRv (36 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_37_ok : walkOkB (cRv (37 + 1)) (tgtRv (37 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_38_ok : walkOkB (cRv (38 + 1)) (tgtRv (38 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_39_ok : walkOkB (cRv (39 + 1)) (tgtRv (39 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_40_ok : walkOkB (cRv (40 + 1)) (tgtRv (40 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_41_ok : walkOkB (cRv (41 + 1)) (tgtRv (41 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_42_ok : walkOkB (cRv (42 + 1)) (tgtRv (42 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_43_ok : walkOkB (cRv (43 + 1)) (tgtRv (43 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_44_ok : walkOkB (cRv (44 + 1)) (tgtRv (44 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_45_ok : walkOkB (cRv (45 + 1)) (tgtRv (45 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_46_ok : walkOkB (cRv (46 + 1)) (tgtRv (46 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_47_ok : walkOkB (cRv (47 + 1)) (tgtRv (47 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_48_ok : walkOkB (cRv (48 + 1)) (tgtRv (48 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_49_ok : walkOkB (cRv (49 + 1)) (tgtRv (49 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_50_ok : walkOkB (cRv (50 + 1)) (tgtRv (50 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_51_ok : walkOkB (cRv (51 + 1)) (tgtRv (51 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_52_ok : walkOkB (cRv (52 + 1)) (tgtRv (52 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)

end

end ProverAsm.Layout.X64.Build

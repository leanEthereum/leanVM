module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2), its placements' scan: the first block not null (`cM1b k`)

The family's members 0 to 52; its check from its members (`all_lt_succ`) is `S2BWalksM1b`'s.

Each walk's leaves edges (`leafOkB`).

Each walk's check is its own declaration, by the kernel in the fast form
(`walkOkB_of_F`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wM1b_0_ok : walkOkB (cM1b 0) (tgtM1b 0) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_1_ok : walkOkB (cM1b 1) (tgtM1b 1) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_2_ok : walkOkB (cM1b 2) (tgtM1b 2) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_3_ok : walkOkB (cM1b 3) (tgtM1b 3) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_4_ok : walkOkB (cM1b 4) (tgtM1b 4) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_5_ok : walkOkB (cM1b 5) (tgtM1b 5) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_6_ok : walkOkB (cM1b 6) (tgtM1b 6) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_7_ok : walkOkB (cM1b 7) (tgtM1b 7) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_8_ok : walkOkB (cM1b 8) (tgtM1b 8) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_9_ok : walkOkB (cM1b 9) (tgtM1b 9) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_10_ok : walkOkB (cM1b 10) (tgtM1b 10) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_11_ok : walkOkB (cM1b 11) (tgtM1b 11) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_12_ok : walkOkB (cM1b 12) (tgtM1b 12) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_13_ok : walkOkB (cM1b 13) (tgtM1b 13) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_14_ok : walkOkB (cM1b 14) (tgtM1b 14) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_15_ok : walkOkB (cM1b 15) (tgtM1b 15) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_16_ok : walkOkB (cM1b 16) (tgtM1b 16) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_17_ok : walkOkB (cM1b 17) (tgtM1b 17) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_18_ok : walkOkB (cM1b 18) (tgtM1b 18) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_19_ok : walkOkB (cM1b 19) (tgtM1b 19) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_20_ok : walkOkB (cM1b 20) (tgtM1b 20) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_21_ok : walkOkB (cM1b 21) (tgtM1b 21) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_22_ok : walkOkB (cM1b 22) (tgtM1b 22) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_23_ok : walkOkB (cM1b 23) (tgtM1b 23) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_24_ok : walkOkB (cM1b 24) (tgtM1b 24) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_25_ok : walkOkB (cM1b 25) (tgtM1b 25) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_26_ok : walkOkB (cM1b 26) (tgtM1b 26) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_27_ok : walkOkB (cM1b 27) (tgtM1b 27) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_28_ok : walkOkB (cM1b 28) (tgtM1b 28) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_29_ok : walkOkB (cM1b 29) (tgtM1b 29) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_30_ok : walkOkB (cM1b 30) (tgtM1b 30) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_31_ok : walkOkB (cM1b 31) (tgtM1b 31) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_32_ok : walkOkB (cM1b 32) (tgtM1b 32) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_33_ok : walkOkB (cM1b 33) (tgtM1b 33) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_34_ok : walkOkB (cM1b 34) (tgtM1b 34) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_35_ok : walkOkB (cM1b 35) (tgtM1b 35) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_36_ok : walkOkB (cM1b 36) (tgtM1b 36) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_37_ok : walkOkB (cM1b 37) (tgtM1b 37) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_38_ok : walkOkB (cM1b 38) (tgtM1b 38) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_39_ok : walkOkB (cM1b 39) (tgtM1b 39) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_40_ok : walkOkB (cM1b 40) (tgtM1b 40) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_41_ok : walkOkB (cM1b 41) (tgtM1b 41) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_42_ok : walkOkB (cM1b 42) (tgtM1b 42) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_43_ok : walkOkB (cM1b 43) (tgtM1b 43) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_44_ok : walkOkB (cM1b 44) (tgtM1b 44) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_45_ok : walkOkB (cM1b 45) (tgtM1b 45) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_46_ok : walkOkB (cM1b 46) (tgtM1b 46) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_47_ok : walkOkB (cM1b 47) (tgtM1b 47) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_48_ok : walkOkB (cM1b 48) (tgtM1b 48) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_49_ok : walkOkB (cM1b 49) (tgtM1b 49) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_50_ok : walkOkB (cM1b 50) (tgtM1b 50) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_51_ok : walkOkB (cM1b 51) (tgtM1b 51) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_52_ok : walkOkB (cM1b 52) (tgtM1b 52) = true :=
  walkOkB_of_F (by decide +kernel)

end

end ProverAsm.Layout.X64.Build

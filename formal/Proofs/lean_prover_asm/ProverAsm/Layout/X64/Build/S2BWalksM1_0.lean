module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2), its placements' scan: the first block's `malloc`'s returns (`cM1 k`)

The family's members 0 to 52; its check from its members (`all_lt_succ`) is `S2BWalksM1`'s.

Each walk's leaves edges (`leafOkB`).

Each walk's check is its own declaration, by the kernel in the fast form
(`walkOkB_of_F`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wM1_0_ok : walkOkB (cM1 0) (tgtM1 0) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_1_ok : walkOkB (cM1 1) (tgtM1 1) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_2_ok : walkOkB (cM1 2) (tgtM1 2) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_3_ok : walkOkB (cM1 3) (tgtM1 3) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_4_ok : walkOkB (cM1 4) (tgtM1 4) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_5_ok : walkOkB (cM1 5) (tgtM1 5) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_6_ok : walkOkB (cM1 6) (tgtM1 6) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_7_ok : walkOkB (cM1 7) (tgtM1 7) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_8_ok : walkOkB (cM1 8) (tgtM1 8) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_9_ok : walkOkB (cM1 9) (tgtM1 9) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_10_ok : walkOkB (cM1 10) (tgtM1 10) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_11_ok : walkOkB (cM1 11) (tgtM1 11) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_12_ok : walkOkB (cM1 12) (tgtM1 12) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_13_ok : walkOkB (cM1 13) (tgtM1 13) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_14_ok : walkOkB (cM1 14) (tgtM1 14) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_15_ok : walkOkB (cM1 15) (tgtM1 15) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_16_ok : walkOkB (cM1 16) (tgtM1 16) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_17_ok : walkOkB (cM1 17) (tgtM1 17) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_18_ok : walkOkB (cM1 18) (tgtM1 18) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_19_ok : walkOkB (cM1 19) (tgtM1 19) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_20_ok : walkOkB (cM1 20) (tgtM1 20) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_21_ok : walkOkB (cM1 21) (tgtM1 21) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_22_ok : walkOkB (cM1 22) (tgtM1 22) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_23_ok : walkOkB (cM1 23) (tgtM1 23) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_24_ok : walkOkB (cM1 24) (tgtM1 24) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_25_ok : walkOkB (cM1 25) (tgtM1 25) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_26_ok : walkOkB (cM1 26) (tgtM1 26) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_27_ok : walkOkB (cM1 27) (tgtM1 27) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_28_ok : walkOkB (cM1 28) (tgtM1 28) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_29_ok : walkOkB (cM1 29) (tgtM1 29) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_30_ok : walkOkB (cM1 30) (tgtM1 30) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_31_ok : walkOkB (cM1 31) (tgtM1 31) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_32_ok : walkOkB (cM1 32) (tgtM1 32) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_33_ok : walkOkB (cM1 33) (tgtM1 33) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_34_ok : walkOkB (cM1 34) (tgtM1 34) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_35_ok : walkOkB (cM1 35) (tgtM1 35) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_36_ok : walkOkB (cM1 36) (tgtM1 36) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_37_ok : walkOkB (cM1 37) (tgtM1 37) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_38_ok : walkOkB (cM1 38) (tgtM1 38) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_39_ok : walkOkB (cM1 39) (tgtM1 39) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_40_ok : walkOkB (cM1 40) (tgtM1 40) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_41_ok : walkOkB (cM1 41) (tgtM1 41) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_42_ok : walkOkB (cM1 42) (tgtM1 42) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_43_ok : walkOkB (cM1 43) (tgtM1 43) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_44_ok : walkOkB (cM1 44) (tgtM1 44) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_45_ok : walkOkB (cM1 45) (tgtM1 45) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_46_ok : walkOkB (cM1 46) (tgtM1 46) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_47_ok : walkOkB (cM1 47) (tgtM1 47) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_48_ok : walkOkB (cM1 48) (tgtM1 48) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_49_ok : walkOkB (cM1 49) (tgtM1 49) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_50_ok : walkOkB (cM1 50) (tgtM1 50) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_51_ok : walkOkB (cM1 51) (tgtM1 51) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_52_ok : walkOkB (cM1 52) (tgtM1 52) = true :=
  walkOkB_of_F (by decide +kernel)

end

end ProverAsm.Layout.X64.Build

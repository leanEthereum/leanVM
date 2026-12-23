module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2), its placements' scan: the scan's heads before the first stacked placement (`cA k`)

The family's members 0 to 52; its check from its members (`all_lt_succ`) is `S2BWalksA`'s.

Each walk's leaves edges (`leafOkB`).

Each walk's check is its own declaration, by the kernel in the fast form
(`walkOkB_of_F`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wA_0_ok : walkOkB (cA 0) (tgtA 0) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_1_ok : walkOkB (cA 1) (tgtA 1) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_2_ok : walkOkB (cA 2) (tgtA 2) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_3_ok : walkOkB (cA 3) (tgtA 3) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_4_ok : walkOkB (cA 4) (tgtA 4) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_5_ok : walkOkB (cA 5) (tgtA 5) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_6_ok : walkOkB (cA 6) (tgtA 6) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_7_ok : walkOkB (cA 7) (tgtA 7) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_8_ok : walkOkB (cA 8) (tgtA 8) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_9_ok : walkOkB (cA 9) (tgtA 9) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_10_ok : walkOkB (cA 10) (tgtA 10) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_11_ok : walkOkB (cA 11) (tgtA 11) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_12_ok : walkOkB (cA 12) (tgtA 12) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_13_ok : walkOkB (cA 13) (tgtA 13) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_14_ok : walkOkB (cA 14) (tgtA 14) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_15_ok : walkOkB (cA 15) (tgtA 15) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_16_ok : walkOkB (cA 16) (tgtA 16) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_17_ok : walkOkB (cA 17) (tgtA 17) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_18_ok : walkOkB (cA 18) (tgtA 18) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_19_ok : walkOkB (cA 19) (tgtA 19) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_20_ok : walkOkB (cA 20) (tgtA 20) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_21_ok : walkOkB (cA 21) (tgtA 21) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_22_ok : walkOkB (cA 22) (tgtA 22) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_23_ok : walkOkB (cA 23) (tgtA 23) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_24_ok : walkOkB (cA 24) (tgtA 24) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_25_ok : walkOkB (cA 25) (tgtA 25) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_26_ok : walkOkB (cA 26) (tgtA 26) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_27_ok : walkOkB (cA 27) (tgtA 27) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_28_ok : walkOkB (cA 28) (tgtA 28) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_29_ok : walkOkB (cA 29) (tgtA 29) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_30_ok : walkOkB (cA 30) (tgtA 30) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_31_ok : walkOkB (cA 31) (tgtA 31) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_32_ok : walkOkB (cA 32) (tgtA 32) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_33_ok : walkOkB (cA 33) (tgtA 33) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_34_ok : walkOkB (cA 34) (tgtA 34) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_35_ok : walkOkB (cA 35) (tgtA 35) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_36_ok : walkOkB (cA 36) (tgtA 36) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_37_ok : walkOkB (cA 37) (tgtA 37) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_38_ok : walkOkB (cA 38) (tgtA 38) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_39_ok : walkOkB (cA 39) (tgtA 39) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_40_ok : walkOkB (cA 40) (tgtA 40) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_41_ok : walkOkB (cA 41) (tgtA 41) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_42_ok : walkOkB (cA 42) (tgtA 42) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_43_ok : walkOkB (cA 43) (tgtA 43) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_44_ok : walkOkB (cA 44) (tgtA 44) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_45_ok : walkOkB (cA 45) (tgtA 45) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_46_ok : walkOkB (cA 46) (tgtA 46) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_47_ok : walkOkB (cA 47) (tgtA 47) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_48_ok : walkOkB (cA 48) (tgtA 48) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_49_ok : walkOkB (cA 49) (tgtA 49) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_50_ok : walkOkB (cA 50) (tgtA 50) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_51_ok : walkOkB (cA 51) (tgtA 51) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_52_ok : walkOkB (cA 52) (tgtA 52) = true :=
  walkOkB_of_F (by decide +kernel)

end

end ProverAsm.Layout.X64.Build

module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the scan's heads before the first stacked placement (`cA k`)

The family's members 0 to 52; its check from its members (`all_lt_succ`) is `S2BWalksA`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fA` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wA_0_ok : walkOkBG (cA 0) (tgtA 0) (fA 0) = true := by
  decide +kernel
theorem wA_1_ok : walkOkBG (cA 1) (tgtA 1) (fA 1) = true := by
  decide +kernel
theorem wA_2_ok : walkOkBG (cA 2) (tgtA 2) (fA 2) = true := by
  decide +kernel
theorem wA_3_ok : walkOkBG (cA 3) (tgtA 3) (fA 3) = true := by
  decide +kernel
theorem wA_4_ok : walkOkBG (cA 4) (tgtA 4) (fA 4) = true := by
  decide +kernel
theorem wA_5_ok : walkOkBG (cA 5) (tgtA 5) (fA 5) = true := by
  decide +kernel
theorem wA_6_ok : walkOkBG (cA 6) (tgtA 6) (fA 6) = true := by
  decide +kernel
theorem wA_7_ok : walkOkBG (cA 7) (tgtA 7) (fA 7) = true := by
  decide +kernel
theorem wA_8_ok : walkOkBG (cA 8) (tgtA 8) (fA 8) = true := by
  decide +kernel
theorem wA_9_ok : walkOkBG (cA 9) (tgtA 9) (fA 9) = true := by
  decide +kernel
theorem wA_10_ok : walkOkBG (cA 10) (tgtA 10) (fA 10) = true := by
  decide +kernel
theorem wA_11_ok : walkOkBG (cA 11) (tgtA 11) (fA 11) = true := by
  decide +kernel
theorem wA_12_ok : walkOkBG (cA 12) (tgtA 12) (fA 12) = true := by
  decide +kernel
theorem wA_13_ok : walkOkBG (cA 13) (tgtA 13) (fA 13) = true := by
  decide +kernel
theorem wA_14_ok : walkOkBG (cA 14) (tgtA 14) (fA 14) = true := by
  decide +kernel
theorem wA_15_ok : walkOkBG (cA 15) (tgtA 15) (fA 15) = true := by
  decide +kernel
theorem wA_16_ok : walkOkBG (cA 16) (tgtA 16) (fA 16) = true := by
  decide +kernel
theorem wA_17_ok : walkOkBG (cA 17) (tgtA 17) (fA 17) = true := by
  decide +kernel
theorem wA_18_ok : walkOkBG (cA 18) (tgtA 18) (fA 18) = true := by
  decide +kernel
theorem wA_19_ok : walkOkBG (cA 19) (tgtA 19) (fA 19) = true := by
  decide +kernel
theorem wA_20_ok : walkOkBG (cA 20) (tgtA 20) (fA 20) = true := by
  decide +kernel
theorem wA_21_ok : walkOkBG (cA 21) (tgtA 21) (fA 21) = true := by
  decide +kernel
theorem wA_22_ok : walkOkBG (cA 22) (tgtA 22) (fA 22) = true := by
  decide +kernel
theorem wA_23_ok : walkOkBG (cA 23) (tgtA 23) (fA 23) = true := by
  decide +kernel
theorem wA_24_ok : walkOkBG (cA 24) (tgtA 24) (fA 24) = true := by
  decide +kernel
theorem wA_25_ok : walkOkBG (cA 25) (tgtA 25) (fA 25) = true := by
  decide +kernel
theorem wA_26_ok : walkOkBG (cA 26) (tgtA 26) (fA 26) = true := by
  decide +kernel
theorem wA_27_ok : walkOkBG (cA 27) (tgtA 27) (fA 27) = true := by
  decide +kernel
theorem wA_28_ok : walkOkBG (cA 28) (tgtA 28) (fA 28) = true := by
  decide +kernel
theorem wA_29_ok : walkOkBG (cA 29) (tgtA 29) (fA 29) = true := by
  decide +kernel
theorem wA_30_ok : walkOkBG (cA 30) (tgtA 30) (fA 30) = true := by
  decide +kernel
theorem wA_31_ok : walkOkBG (cA 31) (tgtA 31) (fA 31) = true := by
  decide +kernel
theorem wA_32_ok : walkOkBG (cA 32) (tgtA 32) (fA 32) = true := by
  decide +kernel
theorem wA_33_ok : walkOkBG (cA 33) (tgtA 33) (fA 33) = true := by
  decide +kernel
theorem wA_34_ok : walkOkBG (cA 34) (tgtA 34) (fA 34) = true := by
  decide +kernel
theorem wA_35_ok : walkOkBG (cA 35) (tgtA 35) (fA 35) = true := by
  decide +kernel
theorem wA_36_ok : walkOkBG (cA 36) (tgtA 36) (fA 36) = true := by
  decide +kernel
theorem wA_37_ok : walkOkBG (cA 37) (tgtA 37) (fA 37) = true := by
  decide +kernel
theorem wA_38_ok : walkOkBG (cA 38) (tgtA 38) (fA 38) = true := by
  decide +kernel
theorem wA_39_ok : walkOkBG (cA 39) (tgtA 39) (fA 39) = true := by
  decide +kernel
theorem wA_40_ok : walkOkBG (cA 40) (tgtA 40) (fA 40) = true := by
  decide +kernel
theorem wA_41_ok : walkOkBG (cA 41) (tgtA 41) (fA 41) = true := by
  decide +kernel
theorem wA_42_ok : walkOkBG (cA 42) (tgtA 42) (fA 42) = true := by
  decide +kernel
theorem wA_43_ok : walkOkBG (cA 43) (tgtA 43) (fA 43) = true := by
  decide +kernel
theorem wA_44_ok : walkOkBG (cA 44) (tgtA 44) (fA 44) = true := by
  decide +kernel
theorem wA_45_ok : walkOkBG (cA 45) (tgtA 45) (fA 45) = true := by
  decide +kernel
theorem wA_46_ok : walkOkBG (cA 46) (tgtA 46) (fA 46) = true := by
  decide +kernel
theorem wA_47_ok : walkOkBG (cA 47) (tgtA 47) (fA 47) = true := by
  decide +kernel
theorem wA_48_ok : walkOkBG (cA 48) (tgtA 48) (fA 48) = true := by
  decide +kernel
theorem wA_49_ok : walkOkBG (cA 49) (tgtA 49) (fA 49) = true := by
  decide +kernel
theorem wA_50_ok : walkOkBG (cA 50) (tgtA 50) (fA 50) = true := by
  decide +kernel
theorem wA_51_ok : walkOkBG (cA 51) (tgtA 51) (fA 51) = true := by
  decide +kernel
theorem wA_52_ok : walkOkBG (cA 52) (tgtA 52) (fA 52) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build

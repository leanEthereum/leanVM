module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the first block's `malloc`'s returns (`cM1 k`)

The family's members 0 to 52; its check from its members (`all_lt_succ`) is `S2BWalksM1`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fM1` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wM1_0_ok : walkOkBG (cM1 0) (tgtM1 0) (fM1 0) = true := by
  decide +kernel
theorem wM1_1_ok : walkOkBG (cM1 1) (tgtM1 1) (fM1 1) = true := by
  decide +kernel
theorem wM1_2_ok : walkOkBG (cM1 2) (tgtM1 2) (fM1 2) = true := by
  decide +kernel
theorem wM1_3_ok : walkOkBG (cM1 3) (tgtM1 3) (fM1 3) = true := by
  decide +kernel
theorem wM1_4_ok : walkOkBG (cM1 4) (tgtM1 4) (fM1 4) = true := by
  decide +kernel
theorem wM1_5_ok : walkOkBG (cM1 5) (tgtM1 5) (fM1 5) = true := by
  decide +kernel
theorem wM1_6_ok : walkOkBG (cM1 6) (tgtM1 6) (fM1 6) = true := by
  decide +kernel
theorem wM1_7_ok : walkOkBG (cM1 7) (tgtM1 7) (fM1 7) = true := by
  decide +kernel
theorem wM1_8_ok : walkOkBG (cM1 8) (tgtM1 8) (fM1 8) = true := by
  decide +kernel
theorem wM1_9_ok : walkOkBG (cM1 9) (tgtM1 9) (fM1 9) = true := by
  decide +kernel
theorem wM1_10_ok : walkOkBG (cM1 10) (tgtM1 10) (fM1 10) = true := by
  decide +kernel
theorem wM1_11_ok : walkOkBG (cM1 11) (tgtM1 11) (fM1 11) = true := by
  decide +kernel
theorem wM1_12_ok : walkOkBG (cM1 12) (tgtM1 12) (fM1 12) = true := by
  decide +kernel
theorem wM1_13_ok : walkOkBG (cM1 13) (tgtM1 13) (fM1 13) = true := by
  decide +kernel
theorem wM1_14_ok : walkOkBG (cM1 14) (tgtM1 14) (fM1 14) = true := by
  decide +kernel
theorem wM1_15_ok : walkOkBG (cM1 15) (tgtM1 15) (fM1 15) = true := by
  decide +kernel
theorem wM1_16_ok : walkOkBG (cM1 16) (tgtM1 16) (fM1 16) = true := by
  decide +kernel
theorem wM1_17_ok : walkOkBG (cM1 17) (tgtM1 17) (fM1 17) = true := by
  decide +kernel
theorem wM1_18_ok : walkOkBG (cM1 18) (tgtM1 18) (fM1 18) = true := by
  decide +kernel
theorem wM1_19_ok : walkOkBG (cM1 19) (tgtM1 19) (fM1 19) = true := by
  decide +kernel
theorem wM1_20_ok : walkOkBG (cM1 20) (tgtM1 20) (fM1 20) = true := by
  decide +kernel
theorem wM1_21_ok : walkOkBG (cM1 21) (tgtM1 21) (fM1 21) = true := by
  decide +kernel
theorem wM1_22_ok : walkOkBG (cM1 22) (tgtM1 22) (fM1 22) = true := by
  decide +kernel
theorem wM1_23_ok : walkOkBG (cM1 23) (tgtM1 23) (fM1 23) = true := by
  decide +kernel
theorem wM1_24_ok : walkOkBG (cM1 24) (tgtM1 24) (fM1 24) = true := by
  decide +kernel
theorem wM1_25_ok : walkOkBG (cM1 25) (tgtM1 25) (fM1 25) = true := by
  decide +kernel
theorem wM1_26_ok : walkOkBG (cM1 26) (tgtM1 26) (fM1 26) = true := by
  decide +kernel
theorem wM1_27_ok : walkOkBG (cM1 27) (tgtM1 27) (fM1 27) = true := by
  decide +kernel
theorem wM1_28_ok : walkOkBG (cM1 28) (tgtM1 28) (fM1 28) = true := by
  decide +kernel
theorem wM1_29_ok : walkOkBG (cM1 29) (tgtM1 29) (fM1 29) = true := by
  decide +kernel
theorem wM1_30_ok : walkOkBG (cM1 30) (tgtM1 30) (fM1 30) = true := by
  decide +kernel
theorem wM1_31_ok : walkOkBG (cM1 31) (tgtM1 31) (fM1 31) = true := by
  decide +kernel
theorem wM1_32_ok : walkOkBG (cM1 32) (tgtM1 32) (fM1 32) = true := by
  decide +kernel
theorem wM1_33_ok : walkOkBG (cM1 33) (tgtM1 33) (fM1 33) = true := by
  decide +kernel
theorem wM1_34_ok : walkOkBG (cM1 34) (tgtM1 34) (fM1 34) = true := by
  decide +kernel
theorem wM1_35_ok : walkOkBG (cM1 35) (tgtM1 35) (fM1 35) = true := by
  decide +kernel
theorem wM1_36_ok : walkOkBG (cM1 36) (tgtM1 36) (fM1 36) = true := by
  decide +kernel
theorem wM1_37_ok : walkOkBG (cM1 37) (tgtM1 37) (fM1 37) = true := by
  decide +kernel
theorem wM1_38_ok : walkOkBG (cM1 38) (tgtM1 38) (fM1 38) = true := by
  decide +kernel
theorem wM1_39_ok : walkOkBG (cM1 39) (tgtM1 39) (fM1 39) = true := by
  decide +kernel
theorem wM1_40_ok : walkOkBG (cM1 40) (tgtM1 40) (fM1 40) = true := by
  decide +kernel
theorem wM1_41_ok : walkOkBG (cM1 41) (tgtM1 41) (fM1 41) = true := by
  decide +kernel
theorem wM1_42_ok : walkOkBG (cM1 42) (tgtM1 42) (fM1 42) = true := by
  decide +kernel
theorem wM1_43_ok : walkOkBG (cM1 43) (tgtM1 43) (fM1 43) = true := by
  decide +kernel
theorem wM1_44_ok : walkOkBG (cM1 44) (tgtM1 44) (fM1 44) = true := by
  decide +kernel
theorem wM1_45_ok : walkOkBG (cM1 45) (tgtM1 45) (fM1 45) = true := by
  decide +kernel
theorem wM1_46_ok : walkOkBG (cM1 46) (tgtM1 46) (fM1 46) = true := by
  decide +kernel
theorem wM1_47_ok : walkOkBG (cM1 47) (tgtM1 47) (fM1 47) = true := by
  decide +kernel
theorem wM1_48_ok : walkOkBG (cM1 48) (tgtM1 48) (fM1 48) = true := by
  decide +kernel
theorem wM1_49_ok : walkOkBG (cM1 49) (tgtM1 49) (fM1 49) = true := by
  decide +kernel
theorem wM1_50_ok : walkOkBG (cM1 50) (tgtM1 50) (fM1 50) = true := by
  decide +kernel
theorem wM1_51_ok : walkOkBG (cM1 51) (tgtM1 51) (fM1 51) = true := by
  decide +kernel
theorem wM1_52_ok : walkOkBG (cM1 52) (tgtM1 52) (fM1 52) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build

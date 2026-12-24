module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the first block not null (`cM1b k`)

The family's members 0 to 52; its check from its members (`all_lt_succ`) is `S2BWalksM1b`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fM1b` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wM1b_0_ok : walkOkBG (cM1b 0) (tgtM1b 0) (fM1b 0) = true := by
  decide +kernel
theorem wM1b_1_ok : walkOkBG (cM1b 1) (tgtM1b 1) (fM1b 1) = true := by
  decide +kernel
theorem wM1b_2_ok : walkOkBG (cM1b 2) (tgtM1b 2) (fM1b 2) = true := by
  decide +kernel
theorem wM1b_3_ok : walkOkBG (cM1b 3) (tgtM1b 3) (fM1b 3) = true := by
  decide +kernel
theorem wM1b_4_ok : walkOkBG (cM1b 4) (tgtM1b 4) (fM1b 4) = true := by
  decide +kernel
theorem wM1b_5_ok : walkOkBG (cM1b 5) (tgtM1b 5) (fM1b 5) = true := by
  decide +kernel
theorem wM1b_6_ok : walkOkBG (cM1b 6) (tgtM1b 6) (fM1b 6) = true := by
  decide +kernel
theorem wM1b_7_ok : walkOkBG (cM1b 7) (tgtM1b 7) (fM1b 7) = true := by
  decide +kernel
theorem wM1b_8_ok : walkOkBG (cM1b 8) (tgtM1b 8) (fM1b 8) = true := by
  decide +kernel
theorem wM1b_9_ok : walkOkBG (cM1b 9) (tgtM1b 9) (fM1b 9) = true := by
  decide +kernel
theorem wM1b_10_ok : walkOkBG (cM1b 10) (tgtM1b 10) (fM1b 10) = true := by
  decide +kernel
theorem wM1b_11_ok : walkOkBG (cM1b 11) (tgtM1b 11) (fM1b 11) = true := by
  decide +kernel
theorem wM1b_12_ok : walkOkBG (cM1b 12) (tgtM1b 12) (fM1b 12) = true := by
  decide +kernel
theorem wM1b_13_ok : walkOkBG (cM1b 13) (tgtM1b 13) (fM1b 13) = true := by
  decide +kernel
theorem wM1b_14_ok : walkOkBG (cM1b 14) (tgtM1b 14) (fM1b 14) = true := by
  decide +kernel
theorem wM1b_15_ok : walkOkBG (cM1b 15) (tgtM1b 15) (fM1b 15) = true := by
  decide +kernel
theorem wM1b_16_ok : walkOkBG (cM1b 16) (tgtM1b 16) (fM1b 16) = true := by
  decide +kernel
theorem wM1b_17_ok : walkOkBG (cM1b 17) (tgtM1b 17) (fM1b 17) = true := by
  decide +kernel
theorem wM1b_18_ok : walkOkBG (cM1b 18) (tgtM1b 18) (fM1b 18) = true := by
  decide +kernel
theorem wM1b_19_ok : walkOkBG (cM1b 19) (tgtM1b 19) (fM1b 19) = true := by
  decide +kernel
theorem wM1b_20_ok : walkOkBG (cM1b 20) (tgtM1b 20) (fM1b 20) = true := by
  decide +kernel
theorem wM1b_21_ok : walkOkBG (cM1b 21) (tgtM1b 21) (fM1b 21) = true := by
  decide +kernel
theorem wM1b_22_ok : walkOkBG (cM1b 22) (tgtM1b 22) (fM1b 22) = true := by
  decide +kernel
theorem wM1b_23_ok : walkOkBG (cM1b 23) (tgtM1b 23) (fM1b 23) = true := by
  decide +kernel
theorem wM1b_24_ok : walkOkBG (cM1b 24) (tgtM1b 24) (fM1b 24) = true := by
  decide +kernel
theorem wM1b_25_ok : walkOkBG (cM1b 25) (tgtM1b 25) (fM1b 25) = true := by
  decide +kernel
theorem wM1b_26_ok : walkOkBG (cM1b 26) (tgtM1b 26) (fM1b 26) = true := by
  decide +kernel
theorem wM1b_27_ok : walkOkBG (cM1b 27) (tgtM1b 27) (fM1b 27) = true := by
  decide +kernel
theorem wM1b_28_ok : walkOkBG (cM1b 28) (tgtM1b 28) (fM1b 28) = true := by
  decide +kernel
theorem wM1b_29_ok : walkOkBG (cM1b 29) (tgtM1b 29) (fM1b 29) = true := by
  decide +kernel
theorem wM1b_30_ok : walkOkBG (cM1b 30) (tgtM1b 30) (fM1b 30) = true := by
  decide +kernel
theorem wM1b_31_ok : walkOkBG (cM1b 31) (tgtM1b 31) (fM1b 31) = true := by
  decide +kernel
theorem wM1b_32_ok : walkOkBG (cM1b 32) (tgtM1b 32) (fM1b 32) = true := by
  decide +kernel
theorem wM1b_33_ok : walkOkBG (cM1b 33) (tgtM1b 33) (fM1b 33) = true := by
  decide +kernel
theorem wM1b_34_ok : walkOkBG (cM1b 34) (tgtM1b 34) (fM1b 34) = true := by
  decide +kernel
theorem wM1b_35_ok : walkOkBG (cM1b 35) (tgtM1b 35) (fM1b 35) = true := by
  decide +kernel
theorem wM1b_36_ok : walkOkBG (cM1b 36) (tgtM1b 36) (fM1b 36) = true := by
  decide +kernel
theorem wM1b_37_ok : walkOkBG (cM1b 37) (tgtM1b 37) (fM1b 37) = true := by
  decide +kernel
theorem wM1b_38_ok : walkOkBG (cM1b 38) (tgtM1b 38) (fM1b 38) = true := by
  decide +kernel
theorem wM1b_39_ok : walkOkBG (cM1b 39) (tgtM1b 39) (fM1b 39) = true := by
  decide +kernel
theorem wM1b_40_ok : walkOkBG (cM1b 40) (tgtM1b 40) (fM1b 40) = true := by
  decide +kernel
theorem wM1b_41_ok : walkOkBG (cM1b 41) (tgtM1b 41) (fM1b 41) = true := by
  decide +kernel
theorem wM1b_42_ok : walkOkBG (cM1b 42) (tgtM1b 42) (fM1b 42) = true := by
  decide +kernel
theorem wM1b_43_ok : walkOkBG (cM1b 43) (tgtM1b 43) (fM1b 43) = true := by
  decide +kernel
theorem wM1b_44_ok : walkOkBG (cM1b 44) (tgtM1b 44) (fM1b 44) = true := by
  decide +kernel
theorem wM1b_45_ok : walkOkBG (cM1b 45) (tgtM1b 45) (fM1b 45) = true := by
  decide +kernel
theorem wM1b_46_ok : walkOkBG (cM1b 46) (tgtM1b 46) (fM1b 46) = true := by
  decide +kernel
theorem wM1b_47_ok : walkOkBG (cM1b 47) (tgtM1b 47) (fM1b 47) = true := by
  decide +kernel
theorem wM1b_48_ok : walkOkBG (cM1b 48) (tgtM1b 48) (fM1b 48) = true := by
  decide +kernel
theorem wM1b_49_ok : walkOkBG (cM1b 49) (tgtM1b 49) (fM1b 49) = true := by
  decide +kernel
theorem wM1b_50_ok : walkOkBG (cM1b 50) (tgtM1b 50) (fM1b 50) = true := by
  decide +kernel
theorem wM1b_51_ok : walkOkBG (cM1b 51) (tgtM1b 51) (fM1b 51) = true := by
  decide +kernel
theorem wM1b_52_ok : walkOkBG (cM1b 52) (tgtM1b 52) (fM1b 52) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build

module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the first block's `malloc`'s returns (`cM1 k`)

The family's members 53 to 105; its check from its members (`all_lt_succ`) is `S2BWalksM1`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fM1` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wM1_53_ok : walkOkBG (cM1 53) (tgtM1 53) (fM1 53) = true := by
  decide +kernel
theorem wM1_54_ok : walkOkBG (cM1 54) (tgtM1 54) (fM1 54) = true := by
  decide +kernel
theorem wM1_55_ok : walkOkBG (cM1 55) (tgtM1 55) (fM1 55) = true := by
  decide +kernel
theorem wM1_56_ok : walkOkBG (cM1 56) (tgtM1 56) (fM1 56) = true := by
  decide +kernel
theorem wM1_57_ok : walkOkBG (cM1 57) (tgtM1 57) (fM1 57) = true := by
  decide +kernel
theorem wM1_58_ok : walkOkBG (cM1 58) (tgtM1 58) (fM1 58) = true := by
  decide +kernel
theorem wM1_59_ok : walkOkBG (cM1 59) (tgtM1 59) (fM1 59) = true := by
  decide +kernel
theorem wM1_60_ok : walkOkBG (cM1 60) (tgtM1 60) (fM1 60) = true := by
  decide +kernel
theorem wM1_61_ok : walkOkBG (cM1 61) (tgtM1 61) (fM1 61) = true := by
  decide +kernel
theorem wM1_62_ok : walkOkBG (cM1 62) (tgtM1 62) (fM1 62) = true := by
  decide +kernel
theorem wM1_63_ok : walkOkBG (cM1 63) (tgtM1 63) (fM1 63) = true := by
  decide +kernel
theorem wM1_64_ok : walkOkBG (cM1 64) (tgtM1 64) (fM1 64) = true := by
  decide +kernel
theorem wM1_65_ok : walkOkBG (cM1 65) (tgtM1 65) (fM1 65) = true := by
  decide +kernel
theorem wM1_66_ok : walkOkBG (cM1 66) (tgtM1 66) (fM1 66) = true := by
  decide +kernel
theorem wM1_67_ok : walkOkBG (cM1 67) (tgtM1 67) (fM1 67) = true := by
  decide +kernel
theorem wM1_68_ok : walkOkBG (cM1 68) (tgtM1 68) (fM1 68) = true := by
  decide +kernel
theorem wM1_69_ok : walkOkBG (cM1 69) (tgtM1 69) (fM1 69) = true := by
  decide +kernel
theorem wM1_70_ok : walkOkBG (cM1 70) (tgtM1 70) (fM1 70) = true := by
  decide +kernel
theorem wM1_71_ok : walkOkBG (cM1 71) (tgtM1 71) (fM1 71) = true := by
  decide +kernel
theorem wM1_72_ok : walkOkBG (cM1 72) (tgtM1 72) (fM1 72) = true := by
  decide +kernel
theorem wM1_73_ok : walkOkBG (cM1 73) (tgtM1 73) (fM1 73) = true := by
  decide +kernel
theorem wM1_74_ok : walkOkBG (cM1 74) (tgtM1 74) (fM1 74) = true := by
  decide +kernel
theorem wM1_75_ok : walkOkBG (cM1 75) (tgtM1 75) (fM1 75) = true := by
  decide +kernel
theorem wM1_76_ok : walkOkBG (cM1 76) (tgtM1 76) (fM1 76) = true := by
  decide +kernel
theorem wM1_77_ok : walkOkBG (cM1 77) (tgtM1 77) (fM1 77) = true := by
  decide +kernel
theorem wM1_78_ok : walkOkBG (cM1 78) (tgtM1 78) (fM1 78) = true := by
  decide +kernel
theorem wM1_79_ok : walkOkBG (cM1 79) (tgtM1 79) (fM1 79) = true := by
  decide +kernel
theorem wM1_80_ok : walkOkBG (cM1 80) (tgtM1 80) (fM1 80) = true := by
  decide +kernel
theorem wM1_81_ok : walkOkBG (cM1 81) (tgtM1 81) (fM1 81) = true := by
  decide +kernel
theorem wM1_82_ok : walkOkBG (cM1 82) (tgtM1 82) (fM1 82) = true := by
  decide +kernel
theorem wM1_83_ok : walkOkBG (cM1 83) (tgtM1 83) (fM1 83) = true := by
  decide +kernel
theorem wM1_84_ok : walkOkBG (cM1 84) (tgtM1 84) (fM1 84) = true := by
  decide +kernel
theorem wM1_85_ok : walkOkBG (cM1 85) (tgtM1 85) (fM1 85) = true := by
  decide +kernel
theorem wM1_86_ok : walkOkBG (cM1 86) (tgtM1 86) (fM1 86) = true := by
  decide +kernel
theorem wM1_87_ok : walkOkBG (cM1 87) (tgtM1 87) (fM1 87) = true := by
  decide +kernel
theorem wM1_88_ok : walkOkBG (cM1 88) (tgtM1 88) (fM1 88) = true := by
  decide +kernel
theorem wM1_89_ok : walkOkBG (cM1 89) (tgtM1 89) (fM1 89) = true := by
  decide +kernel
theorem wM1_90_ok : walkOkBG (cM1 90) (tgtM1 90) (fM1 90) = true := by
  decide +kernel
theorem wM1_91_ok : walkOkBG (cM1 91) (tgtM1 91) (fM1 91) = true := by
  decide +kernel
theorem wM1_92_ok : walkOkBG (cM1 92) (tgtM1 92) (fM1 92) = true := by
  decide +kernel
theorem wM1_93_ok : walkOkBG (cM1 93) (tgtM1 93) (fM1 93) = true := by
  decide +kernel
theorem wM1_94_ok : walkOkBG (cM1 94) (tgtM1 94) (fM1 94) = true := by
  decide +kernel
theorem wM1_95_ok : walkOkBG (cM1 95) (tgtM1 95) (fM1 95) = true := by
  decide +kernel
theorem wM1_96_ok : walkOkBG (cM1 96) (tgtM1 96) (fM1 96) = true := by
  decide +kernel
theorem wM1_97_ok : walkOkBG (cM1 97) (tgtM1 97) (fM1 97) = true := by
  decide +kernel
theorem wM1_98_ok : walkOkBG (cM1 98) (tgtM1 98) (fM1 98) = true := by
  decide +kernel
theorem wM1_99_ok : walkOkBG (cM1 99) (tgtM1 99) (fM1 99) = true := by
  decide +kernel
theorem wM1_100_ok : walkOkBG (cM1 100) (tgtM1 100) (fM1 100) = true := by
  decide +kernel
theorem wM1_101_ok : walkOkBG (cM1 101) (tgtM1 101) (fM1 101) = true := by
  decide +kernel
theorem wM1_102_ok : walkOkBG (cM1 102) (tgtM1 102) (fM1 102) = true := by
  decide +kernel
theorem wM1_103_ok : walkOkBG (cM1 103) (tgtM1 103) (fM1 103) = true := by
  decide +kernel
theorem wM1_104_ok : walkOkBG (cM1 104) (tgtM1 104) (fM1 104) = true := by
  decide +kernel
theorem wM1_105_ok : walkOkBG (cM1 105) (tgtM1 105) (fM1 105) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build

module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2), its placements' scan: the first block's `malloc`'s returns (`cM1 k`)

The family's members 53 to 105; its check from its members (`all_lt_succ`) is `S2BWalksM1`'s.

Each walk's leaves edges (`leafOkB`).

Each walk's check is its own declaration, by the kernel in the fast form
(`walkOkB_of_F`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wM1_53_ok : walkOkB (cM1 53) (tgtM1 53) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_54_ok : walkOkB (cM1 54) (tgtM1 54) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_55_ok : walkOkB (cM1 55) (tgtM1 55) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_56_ok : walkOkB (cM1 56) (tgtM1 56) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_57_ok : walkOkB (cM1 57) (tgtM1 57) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_58_ok : walkOkB (cM1 58) (tgtM1 58) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_59_ok : walkOkB (cM1 59) (tgtM1 59) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_60_ok : walkOkB (cM1 60) (tgtM1 60) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_61_ok : walkOkB (cM1 61) (tgtM1 61) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_62_ok : walkOkB (cM1 62) (tgtM1 62) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_63_ok : walkOkB (cM1 63) (tgtM1 63) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_64_ok : walkOkB (cM1 64) (tgtM1 64) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_65_ok : walkOkB (cM1 65) (tgtM1 65) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_66_ok : walkOkB (cM1 66) (tgtM1 66) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_67_ok : walkOkB (cM1 67) (tgtM1 67) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_68_ok : walkOkB (cM1 68) (tgtM1 68) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_69_ok : walkOkB (cM1 69) (tgtM1 69) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_70_ok : walkOkB (cM1 70) (tgtM1 70) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_71_ok : walkOkB (cM1 71) (tgtM1 71) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_72_ok : walkOkB (cM1 72) (tgtM1 72) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_73_ok : walkOkB (cM1 73) (tgtM1 73) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_74_ok : walkOkB (cM1 74) (tgtM1 74) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_75_ok : walkOkB (cM1 75) (tgtM1 75) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_76_ok : walkOkB (cM1 76) (tgtM1 76) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_77_ok : walkOkB (cM1 77) (tgtM1 77) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_78_ok : walkOkB (cM1 78) (tgtM1 78) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_79_ok : walkOkB (cM1 79) (tgtM1 79) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_80_ok : walkOkB (cM1 80) (tgtM1 80) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_81_ok : walkOkB (cM1 81) (tgtM1 81) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_82_ok : walkOkB (cM1 82) (tgtM1 82) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_83_ok : walkOkB (cM1 83) (tgtM1 83) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_84_ok : walkOkB (cM1 84) (tgtM1 84) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_85_ok : walkOkB (cM1 85) (tgtM1 85) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_86_ok : walkOkB (cM1 86) (tgtM1 86) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_87_ok : walkOkB (cM1 87) (tgtM1 87) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_88_ok : walkOkB (cM1 88) (tgtM1 88) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_89_ok : walkOkB (cM1 89) (tgtM1 89) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_90_ok : walkOkB (cM1 90) (tgtM1 90) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_91_ok : walkOkB (cM1 91) (tgtM1 91) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_92_ok : walkOkB (cM1 92) (tgtM1 92) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_93_ok : walkOkB (cM1 93) (tgtM1 93) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_94_ok : walkOkB (cM1 94) (tgtM1 94) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_95_ok : walkOkB (cM1 95) (tgtM1 95) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_96_ok : walkOkB (cM1 96) (tgtM1 96) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_97_ok : walkOkB (cM1 97) (tgtM1 97) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_98_ok : walkOkB (cM1 98) (tgtM1 98) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_99_ok : walkOkB (cM1 99) (tgtM1 99) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_100_ok : walkOkB (cM1 100) (tgtM1 100) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_101_ok : walkOkB (cM1 101) (tgtM1 101) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_102_ok : walkOkB (cM1 102) (tgtM1 102) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_103_ok : walkOkB (cM1 103) (tgtM1 103) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_104_ok : walkOkB (cM1 104) (tgtM1 104) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_105_ok : walkOkB (cM1 105) (tgtM1 105) = true :=
  walkOkB_of_F (by decide +kernel)

end

end ProverAsm.Layout.X64.Build

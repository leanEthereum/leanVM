module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2), its placements' scan: the first block not null (`cM1b k`)

The family's members 53 to 105; its check from its members (`all_lt_succ`) is `S2BWalksM1b`'s.

Each walk's leaves edges (`leafOkB`).

Each walk's check is its own declaration, by the kernel in the fast form
(`walkOkB_of_F`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wM1b_53_ok : walkOkB (cM1b 53) (tgtM1b 53) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_54_ok : walkOkB (cM1b 54) (tgtM1b 54) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_55_ok : walkOkB (cM1b 55) (tgtM1b 55) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_56_ok : walkOkB (cM1b 56) (tgtM1b 56) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_57_ok : walkOkB (cM1b 57) (tgtM1b 57) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_58_ok : walkOkB (cM1b 58) (tgtM1b 58) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_59_ok : walkOkB (cM1b 59) (tgtM1b 59) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_60_ok : walkOkB (cM1b 60) (tgtM1b 60) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_61_ok : walkOkB (cM1b 61) (tgtM1b 61) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_62_ok : walkOkB (cM1b 62) (tgtM1b 62) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_63_ok : walkOkB (cM1b 63) (tgtM1b 63) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_64_ok : walkOkB (cM1b 64) (tgtM1b 64) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_65_ok : walkOkB (cM1b 65) (tgtM1b 65) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_66_ok : walkOkB (cM1b 66) (tgtM1b 66) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_67_ok : walkOkB (cM1b 67) (tgtM1b 67) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_68_ok : walkOkB (cM1b 68) (tgtM1b 68) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_69_ok : walkOkB (cM1b 69) (tgtM1b 69) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_70_ok : walkOkB (cM1b 70) (tgtM1b 70) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_71_ok : walkOkB (cM1b 71) (tgtM1b 71) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_72_ok : walkOkB (cM1b 72) (tgtM1b 72) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_73_ok : walkOkB (cM1b 73) (tgtM1b 73) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_74_ok : walkOkB (cM1b 74) (tgtM1b 74) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_75_ok : walkOkB (cM1b 75) (tgtM1b 75) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_76_ok : walkOkB (cM1b 76) (tgtM1b 76) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_77_ok : walkOkB (cM1b 77) (tgtM1b 77) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_78_ok : walkOkB (cM1b 78) (tgtM1b 78) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_79_ok : walkOkB (cM1b 79) (tgtM1b 79) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_80_ok : walkOkB (cM1b 80) (tgtM1b 80) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_81_ok : walkOkB (cM1b 81) (tgtM1b 81) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_82_ok : walkOkB (cM1b 82) (tgtM1b 82) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_83_ok : walkOkB (cM1b 83) (tgtM1b 83) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_84_ok : walkOkB (cM1b 84) (tgtM1b 84) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_85_ok : walkOkB (cM1b 85) (tgtM1b 85) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_86_ok : walkOkB (cM1b 86) (tgtM1b 86) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_87_ok : walkOkB (cM1b 87) (tgtM1b 87) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_88_ok : walkOkB (cM1b 88) (tgtM1b 88) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_89_ok : walkOkB (cM1b 89) (tgtM1b 89) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_90_ok : walkOkB (cM1b 90) (tgtM1b 90) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_91_ok : walkOkB (cM1b 91) (tgtM1b 91) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_92_ok : walkOkB (cM1b 92) (tgtM1b 92) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_93_ok : walkOkB (cM1b 93) (tgtM1b 93) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_94_ok : walkOkB (cM1b 94) (tgtM1b 94) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_95_ok : walkOkB (cM1b 95) (tgtM1b 95) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_96_ok : walkOkB (cM1b 96) (tgtM1b 96) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_97_ok : walkOkB (cM1b 97) (tgtM1b 97) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_98_ok : walkOkB (cM1b 98) (tgtM1b 98) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_99_ok : walkOkB (cM1b 99) (tgtM1b 99) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_100_ok : walkOkB (cM1b 100) (tgtM1b 100) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_101_ok : walkOkB (cM1b 101) (tgtM1b 101) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_102_ok : walkOkB (cM1b 102) (tgtM1b 102) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_103_ok : walkOkB (cM1b 103) (tgtM1b 103) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_104_ok : walkOkB (cM1b 104) (tgtM1b 104) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_105_ok : walkOkB (cM1b 105) (tgtM1b 105) = true :=
  walkOkB_of_F (by decide +kernel)

end

end ProverAsm.Layout.X64.Build

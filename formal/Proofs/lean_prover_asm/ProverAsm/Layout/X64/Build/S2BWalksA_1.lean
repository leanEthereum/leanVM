module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2), its placements' scan: the scan's heads before the first stacked placement (`cA k`)

The family's members 53 to 105; its check from its members (`all_lt_succ`) is `S2BWalksA`'s.

Each walk's leaves edges (`leafOkB`).

Each walk's check is its own declaration, by the kernel in the fast form
(`walkOkB_of_F`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wA_53_ok : walkOkB (cA 53) (tgtA 53) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_54_ok : walkOkB (cA 54) (tgtA 54) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_55_ok : walkOkB (cA 55) (tgtA 55) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_56_ok : walkOkB (cA 56) (tgtA 56) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_57_ok : walkOkB (cA 57) (tgtA 57) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_58_ok : walkOkB (cA 58) (tgtA 58) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_59_ok : walkOkB (cA 59) (tgtA 59) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_60_ok : walkOkB (cA 60) (tgtA 60) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_61_ok : walkOkB (cA 61) (tgtA 61) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_62_ok : walkOkB (cA 62) (tgtA 62) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_63_ok : walkOkB (cA 63) (tgtA 63) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_64_ok : walkOkB (cA 64) (tgtA 64) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_65_ok : walkOkB (cA 65) (tgtA 65) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_66_ok : walkOkB (cA 66) (tgtA 66) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_67_ok : walkOkB (cA 67) (tgtA 67) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_68_ok : walkOkB (cA 68) (tgtA 68) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_69_ok : walkOkB (cA 69) (tgtA 69) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_70_ok : walkOkB (cA 70) (tgtA 70) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_71_ok : walkOkB (cA 71) (tgtA 71) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_72_ok : walkOkB (cA 72) (tgtA 72) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_73_ok : walkOkB (cA 73) (tgtA 73) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_74_ok : walkOkB (cA 74) (tgtA 74) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_75_ok : walkOkB (cA 75) (tgtA 75) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_76_ok : walkOkB (cA 76) (tgtA 76) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_77_ok : walkOkB (cA 77) (tgtA 77) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_78_ok : walkOkB (cA 78) (tgtA 78) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_79_ok : walkOkB (cA 79) (tgtA 79) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_80_ok : walkOkB (cA 80) (tgtA 80) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_81_ok : walkOkB (cA 81) (tgtA 81) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_82_ok : walkOkB (cA 82) (tgtA 82) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_83_ok : walkOkB (cA 83) (tgtA 83) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_84_ok : walkOkB (cA 84) (tgtA 84) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_85_ok : walkOkB (cA 85) (tgtA 85) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_86_ok : walkOkB (cA 86) (tgtA 86) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_87_ok : walkOkB (cA 87) (tgtA 87) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_88_ok : walkOkB (cA 88) (tgtA 88) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_89_ok : walkOkB (cA 89) (tgtA 89) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_90_ok : walkOkB (cA 90) (tgtA 90) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_91_ok : walkOkB (cA 91) (tgtA 91) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_92_ok : walkOkB (cA 92) (tgtA 92) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_93_ok : walkOkB (cA 93) (tgtA 93) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_94_ok : walkOkB (cA 94) (tgtA 94) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_95_ok : walkOkB (cA 95) (tgtA 95) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_96_ok : walkOkB (cA 96) (tgtA 96) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_97_ok : walkOkB (cA 97) (tgtA 97) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_98_ok : walkOkB (cA 98) (tgtA 98) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_99_ok : walkOkB (cA 99) (tgtA 99) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_100_ok : walkOkB (cA 100) (tgtA 100) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_101_ok : walkOkB (cA 101) (tgtA 101) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_102_ok : walkOkB (cA 102) (tgtA 102) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_103_ok : walkOkB (cA 103) (tgtA 103) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_104_ok : walkOkB (cA 104) (tgtA 104) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_105_ok : walkOkB (cA 105) (tgtA 105) = true :=
  walkOkB_of_F (by decide +kernel)

end

end ProverAsm.Layout.X64.Build

module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2), its placements' scan: the scan's heads before the first stacked placement (`cA k`)

Each walk's leaves edges (`leafOkB`).

Each walk's check is its own declaration, by the kernel in the fast form
(`walkOkB_of_F`); the family's check from its members (`all_lt_succ`).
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
theorem wA_106_ok : walkOkB (cA 106) (tgtA 106) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_107_ok : walkOkB (cA 107) (tgtA 107) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_108_ok : walkOkB (cA 108) (tgtA 108) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_109_ok : walkOkB (cA 109) (tgtA 109) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_110_ok : walkOkB (cA 110) (tgtA 110) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_111_ok : walkOkB (cA 111) (tgtA 111) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_112_ok : walkOkB (cA 112) (tgtA 112) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_113_ok : walkOkB (cA 113) (tgtA 113) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_114_ok : walkOkB (cA 114) (tgtA 114) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_115_ok : walkOkB (cA 115) (tgtA 115) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_116_ok : walkOkB (cA 116) (tgtA 116) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_117_ok : walkOkB (cA 117) (tgtA 117) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_118_ok : walkOkB (cA 118) (tgtA 118) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_119_ok : walkOkB (cA 119) (tgtA 119) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_120_ok : walkOkB (cA 120) (tgtA 120) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_121_ok : walkOkB (cA 121) (tgtA 121) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_122_ok : walkOkB (cA 122) (tgtA 122) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_123_ok : walkOkB (cA 123) (tgtA 123) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_124_ok : walkOkB (cA 124) (tgtA 124) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_125_ok : walkOkB (cA 125) (tgtA 125) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_126_ok : walkOkB (cA 126) (tgtA 126) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_127_ok : walkOkB (cA 127) (tgtA 127) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_128_ok : walkOkB (cA 128) (tgtA 128) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_129_ok : walkOkB (cA 129) (tgtA 129) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_130_ok : walkOkB (cA 130) (tgtA 130) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_131_ok : walkOkB (cA 131) (tgtA 131) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_132_ok : walkOkB (cA 132) (tgtA 132) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_133_ok : walkOkB (cA 133) (tgtA 133) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_134_ok : walkOkB (cA 134) (tgtA 134) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_135_ok : walkOkB (cA 135) (tgtA 135) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_136_ok : walkOkB (cA 136) (tgtA 136) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_137_ok : walkOkB (cA 137) (tgtA 137) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_138_ok : walkOkB (cA 138) (tgtA 138) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_139_ok : walkOkB (cA 139) (tgtA 139) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_140_ok : walkOkB (cA 140) (tgtA 140) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_141_ok : walkOkB (cA 141) (tgtA 141) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_142_ok : walkOkB (cA 142) (tgtA 142) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_143_ok : walkOkB (cA 143) (tgtA 143) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_144_ok : walkOkB (cA 144) (tgtA 144) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_145_ok : walkOkB (cA 145) (tgtA 145) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_146_ok : walkOkB (cA 146) (tgtA 146) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_147_ok : walkOkB (cA 147) (tgtA 147) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_148_ok : walkOkB (cA 148) (tgtA 148) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_149_ok : walkOkB (cA 149) (tgtA 149) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_150_ok : walkOkB (cA 150) (tgtA 150) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_151_ok : walkOkB (cA 151) (tgtA 151) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_152_ok : walkOkB (cA 152) (tgtA 152) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_153_ok : walkOkB (cA 153) (tgtA 153) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_154_ok : walkOkB (cA 154) (tgtA 154) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_155_ok : walkOkB (cA 155) (tgtA 155) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_156_ok : walkOkB (cA 156) (tgtA 156) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_157_ok : walkOkB (cA 157) (tgtA 157) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_158_ok : walkOkB (cA 158) (tgtA 158) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_159_ok : walkOkB (cA 159) (tgtA 159) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_160_ok : walkOkB (cA 160) (tgtA 160) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_161_ok : walkOkB (cA 161) (tgtA 161) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_162_ok : walkOkB (cA 162) (tgtA 162) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_163_ok : walkOkB (cA 163) (tgtA 163) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_164_ok : walkOkB (cA 164) (tgtA 164) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_165_ok : walkOkB (cA 165) (tgtA 165) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_166_ok : walkOkB (cA 166) (tgtA 166) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_167_ok : walkOkB (cA 167) (tgtA 167) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_168_ok : walkOkB (cA 168) (tgtA 168) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_169_ok : walkOkB (cA 169) (tgtA 169) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_170_ok : walkOkB (cA 170) (tgtA 170) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_171_ok : walkOkB (cA 171) (tgtA 171) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_172_ok : walkOkB (cA 172) (tgtA 172) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_173_ok : walkOkB (cA 173) (tgtA 173) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_174_ok : walkOkB (cA 174) (tgtA 174) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_175_ok : walkOkB (cA 175) (tgtA 175) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_176_ok : walkOkB (cA 176) (tgtA 176) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_177_ok : walkOkB (cA 177) (tgtA 177) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_178_ok : walkOkB (cA 178) (tgtA 178) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_179_ok : walkOkB (cA 179) (tgtA 179) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_180_ok : walkOkB (cA 180) (tgtA 180) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_181_ok : walkOkB (cA 181) (tgtA 181) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_182_ok : walkOkB (cA 182) (tgtA 182) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_183_ok : walkOkB (cA 183) (tgtA 183) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_184_ok : walkOkB (cA 184) (tgtA 184) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_185_ok : walkOkB (cA 185) (tgtA 185) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_186_ok : walkOkB (cA 186) (tgtA 186) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_187_ok : walkOkB (cA 187) (tgtA 187) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_188_ok : walkOkB (cA 188) (tgtA 188) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_189_ok : walkOkB (cA 189) (tgtA 189) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_190_ok : walkOkB (cA 190) (tgtA 190) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_191_ok : walkOkB (cA 191) (tgtA 191) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_192_ok : walkOkB (cA 192) (tgtA 192) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_193_ok : walkOkB (cA 193) (tgtA 193) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_194_ok : walkOkB (cA 194) (tgtA 194) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_195_ok : walkOkB (cA 195) (tgtA 195) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_196_ok : walkOkB (cA 196) (tgtA 196) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_197_ok : walkOkB (cA 197) (tgtA 197) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_198_ok : walkOkB (cA 198) (tgtA 198) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_199_ok : walkOkB (cA 199) (tgtA 199) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_200_ok : walkOkB (cA 200) (tgtA 200) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_201_ok : walkOkB (cA 201) (tgtA 201) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_202_ok : walkOkB (cA 202) (tgtA 202) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_203_ok : walkOkB (cA 203) (tgtA 203) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_204_ok : walkOkB (cA 204) (tgtA 204) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_205_ok : walkOkB (cA 205) (tgtA 205) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_206_ok : walkOkB (cA 206) (tgtA 206) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_207_ok : walkOkB (cA 207) (tgtA 207) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_208_ok : walkOkB (cA 208) (tgtA 208) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_209_ok : walkOkB (cA 209) (tgtA 209) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_210_ok : walkOkB (cA 210) (tgtA 210) = true :=
  walkOkB_of_F (by decide +kernel)

theorem wA_ok : ∀ k : Fin 211, walkOkB (cA k) (tgtA k) = true := by
  have h : ∀ k < 211, walkOkB (cA k) (tgtA k) = true := by
    refine all_lt_succ ?_ wA_210_ok
    refine all_lt_succ ?_ wA_209_ok
    refine all_lt_succ ?_ wA_208_ok
    refine all_lt_succ ?_ wA_207_ok
    refine all_lt_succ ?_ wA_206_ok
    refine all_lt_succ ?_ wA_205_ok
    refine all_lt_succ ?_ wA_204_ok
    refine all_lt_succ ?_ wA_203_ok
    refine all_lt_succ ?_ wA_202_ok
    refine all_lt_succ ?_ wA_201_ok
    refine all_lt_succ ?_ wA_200_ok
    refine all_lt_succ ?_ wA_199_ok
    refine all_lt_succ ?_ wA_198_ok
    refine all_lt_succ ?_ wA_197_ok
    refine all_lt_succ ?_ wA_196_ok
    refine all_lt_succ ?_ wA_195_ok
    refine all_lt_succ ?_ wA_194_ok
    refine all_lt_succ ?_ wA_193_ok
    refine all_lt_succ ?_ wA_192_ok
    refine all_lt_succ ?_ wA_191_ok
    refine all_lt_succ ?_ wA_190_ok
    refine all_lt_succ ?_ wA_189_ok
    refine all_lt_succ ?_ wA_188_ok
    refine all_lt_succ ?_ wA_187_ok
    refine all_lt_succ ?_ wA_186_ok
    refine all_lt_succ ?_ wA_185_ok
    refine all_lt_succ ?_ wA_184_ok
    refine all_lt_succ ?_ wA_183_ok
    refine all_lt_succ ?_ wA_182_ok
    refine all_lt_succ ?_ wA_181_ok
    refine all_lt_succ ?_ wA_180_ok
    refine all_lt_succ ?_ wA_179_ok
    refine all_lt_succ ?_ wA_178_ok
    refine all_lt_succ ?_ wA_177_ok
    refine all_lt_succ ?_ wA_176_ok
    refine all_lt_succ ?_ wA_175_ok
    refine all_lt_succ ?_ wA_174_ok
    refine all_lt_succ ?_ wA_173_ok
    refine all_lt_succ ?_ wA_172_ok
    refine all_lt_succ ?_ wA_171_ok
    refine all_lt_succ ?_ wA_170_ok
    refine all_lt_succ ?_ wA_169_ok
    refine all_lt_succ ?_ wA_168_ok
    refine all_lt_succ ?_ wA_167_ok
    refine all_lt_succ ?_ wA_166_ok
    refine all_lt_succ ?_ wA_165_ok
    refine all_lt_succ ?_ wA_164_ok
    refine all_lt_succ ?_ wA_163_ok
    refine all_lt_succ ?_ wA_162_ok
    refine all_lt_succ ?_ wA_161_ok
    refine all_lt_succ ?_ wA_160_ok
    refine all_lt_succ ?_ wA_159_ok
    refine all_lt_succ ?_ wA_158_ok
    refine all_lt_succ ?_ wA_157_ok
    refine all_lt_succ ?_ wA_156_ok
    refine all_lt_succ ?_ wA_155_ok
    refine all_lt_succ ?_ wA_154_ok
    refine all_lt_succ ?_ wA_153_ok
    refine all_lt_succ ?_ wA_152_ok
    refine all_lt_succ ?_ wA_151_ok
    refine all_lt_succ ?_ wA_150_ok
    refine all_lt_succ ?_ wA_149_ok
    refine all_lt_succ ?_ wA_148_ok
    refine all_lt_succ ?_ wA_147_ok
    refine all_lt_succ ?_ wA_146_ok
    refine all_lt_succ ?_ wA_145_ok
    refine all_lt_succ ?_ wA_144_ok
    refine all_lt_succ ?_ wA_143_ok
    refine all_lt_succ ?_ wA_142_ok
    refine all_lt_succ ?_ wA_141_ok
    refine all_lt_succ ?_ wA_140_ok
    refine all_lt_succ ?_ wA_139_ok
    refine all_lt_succ ?_ wA_138_ok
    refine all_lt_succ ?_ wA_137_ok
    refine all_lt_succ ?_ wA_136_ok
    refine all_lt_succ ?_ wA_135_ok
    refine all_lt_succ ?_ wA_134_ok
    refine all_lt_succ ?_ wA_133_ok
    refine all_lt_succ ?_ wA_132_ok
    refine all_lt_succ ?_ wA_131_ok
    refine all_lt_succ ?_ wA_130_ok
    refine all_lt_succ ?_ wA_129_ok
    refine all_lt_succ ?_ wA_128_ok
    refine all_lt_succ ?_ wA_127_ok
    refine all_lt_succ ?_ wA_126_ok
    refine all_lt_succ ?_ wA_125_ok
    refine all_lt_succ ?_ wA_124_ok
    refine all_lt_succ ?_ wA_123_ok
    refine all_lt_succ ?_ wA_122_ok
    refine all_lt_succ ?_ wA_121_ok
    refine all_lt_succ ?_ wA_120_ok
    refine all_lt_succ ?_ wA_119_ok
    refine all_lt_succ ?_ wA_118_ok
    refine all_lt_succ ?_ wA_117_ok
    refine all_lt_succ ?_ wA_116_ok
    refine all_lt_succ ?_ wA_115_ok
    refine all_lt_succ ?_ wA_114_ok
    refine all_lt_succ ?_ wA_113_ok
    refine all_lt_succ ?_ wA_112_ok
    refine all_lt_succ ?_ wA_111_ok
    refine all_lt_succ ?_ wA_110_ok
    refine all_lt_succ ?_ wA_109_ok
    refine all_lt_succ ?_ wA_108_ok
    refine all_lt_succ ?_ wA_107_ok
    refine all_lt_succ ?_ wA_106_ok
    refine all_lt_succ ?_ wA_105_ok
    refine all_lt_succ ?_ wA_104_ok
    refine all_lt_succ ?_ wA_103_ok
    refine all_lt_succ ?_ wA_102_ok
    refine all_lt_succ ?_ wA_101_ok
    refine all_lt_succ ?_ wA_100_ok
    refine all_lt_succ ?_ wA_99_ok
    refine all_lt_succ ?_ wA_98_ok
    refine all_lt_succ ?_ wA_97_ok
    refine all_lt_succ ?_ wA_96_ok
    refine all_lt_succ ?_ wA_95_ok
    refine all_lt_succ ?_ wA_94_ok
    refine all_lt_succ ?_ wA_93_ok
    refine all_lt_succ ?_ wA_92_ok
    refine all_lt_succ ?_ wA_91_ok
    refine all_lt_succ ?_ wA_90_ok
    refine all_lt_succ ?_ wA_89_ok
    refine all_lt_succ ?_ wA_88_ok
    refine all_lt_succ ?_ wA_87_ok
    refine all_lt_succ ?_ wA_86_ok
    refine all_lt_succ ?_ wA_85_ok
    refine all_lt_succ ?_ wA_84_ok
    refine all_lt_succ ?_ wA_83_ok
    refine all_lt_succ ?_ wA_82_ok
    refine all_lt_succ ?_ wA_81_ok
    refine all_lt_succ ?_ wA_80_ok
    refine all_lt_succ ?_ wA_79_ok
    refine all_lt_succ ?_ wA_78_ok
    refine all_lt_succ ?_ wA_77_ok
    refine all_lt_succ ?_ wA_76_ok
    refine all_lt_succ ?_ wA_75_ok
    refine all_lt_succ ?_ wA_74_ok
    refine all_lt_succ ?_ wA_73_ok
    refine all_lt_succ ?_ wA_72_ok
    refine all_lt_succ ?_ wA_71_ok
    refine all_lt_succ ?_ wA_70_ok
    refine all_lt_succ ?_ wA_69_ok
    refine all_lt_succ ?_ wA_68_ok
    refine all_lt_succ ?_ wA_67_ok
    refine all_lt_succ ?_ wA_66_ok
    refine all_lt_succ ?_ wA_65_ok
    refine all_lt_succ ?_ wA_64_ok
    refine all_lt_succ ?_ wA_63_ok
    refine all_lt_succ ?_ wA_62_ok
    refine all_lt_succ ?_ wA_61_ok
    refine all_lt_succ ?_ wA_60_ok
    refine all_lt_succ ?_ wA_59_ok
    refine all_lt_succ ?_ wA_58_ok
    refine all_lt_succ ?_ wA_57_ok
    refine all_lt_succ ?_ wA_56_ok
    refine all_lt_succ ?_ wA_55_ok
    refine all_lt_succ ?_ wA_54_ok
    refine all_lt_succ ?_ wA_53_ok
    refine all_lt_succ ?_ wA_52_ok
    refine all_lt_succ ?_ wA_51_ok
    refine all_lt_succ ?_ wA_50_ok
    refine all_lt_succ ?_ wA_49_ok
    refine all_lt_succ ?_ wA_48_ok
    refine all_lt_succ ?_ wA_47_ok
    refine all_lt_succ ?_ wA_46_ok
    refine all_lt_succ ?_ wA_45_ok
    refine all_lt_succ ?_ wA_44_ok
    refine all_lt_succ ?_ wA_43_ok
    refine all_lt_succ ?_ wA_42_ok
    refine all_lt_succ ?_ wA_41_ok
    refine all_lt_succ ?_ wA_40_ok
    refine all_lt_succ ?_ wA_39_ok
    refine all_lt_succ ?_ wA_38_ok
    refine all_lt_succ ?_ wA_37_ok
    refine all_lt_succ ?_ wA_36_ok
    refine all_lt_succ ?_ wA_35_ok
    refine all_lt_succ ?_ wA_34_ok
    refine all_lt_succ ?_ wA_33_ok
    refine all_lt_succ ?_ wA_32_ok
    refine all_lt_succ ?_ wA_31_ok
    refine all_lt_succ ?_ wA_30_ok
    refine all_lt_succ ?_ wA_29_ok
    refine all_lt_succ ?_ wA_28_ok
    refine all_lt_succ ?_ wA_27_ok
    refine all_lt_succ ?_ wA_26_ok
    refine all_lt_succ ?_ wA_25_ok
    refine all_lt_succ ?_ wA_24_ok
    refine all_lt_succ ?_ wA_23_ok
    refine all_lt_succ ?_ wA_22_ok
    refine all_lt_succ ?_ wA_21_ok
    refine all_lt_succ ?_ wA_20_ok
    refine all_lt_succ ?_ wA_19_ok
    refine all_lt_succ ?_ wA_18_ok
    refine all_lt_succ ?_ wA_17_ok
    refine all_lt_succ ?_ wA_16_ok
    refine all_lt_succ ?_ wA_15_ok
    refine all_lt_succ ?_ wA_14_ok
    refine all_lt_succ ?_ wA_13_ok
    refine all_lt_succ ?_ wA_12_ok
    refine all_lt_succ ?_ wA_11_ok
    refine all_lt_succ ?_ wA_10_ok
    refine all_lt_succ ?_ wA_9_ok
    refine all_lt_succ ?_ wA_8_ok
    refine all_lt_succ ?_ wA_7_ok
    refine all_lt_succ ?_ wA_6_ok
    refine all_lt_succ ?_ wA_5_ok
    refine all_lt_succ ?_ wA_4_ok
    refine all_lt_succ ?_ wA_3_ok
    refine all_lt_succ ?_ wA_2_ok
    refine all_lt_succ ?_ wA_1_ok
    refine all_lt_succ ?_ wA_0_ok
    exact all_lt_zero
  exact fun k => h k k.2

end

end ProverAsm.Layout.X64.Build

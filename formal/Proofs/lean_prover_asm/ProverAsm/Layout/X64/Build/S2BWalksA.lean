module

public import ProverAsm.Layout.X64.Build.S2BWalksA_0
public import ProverAsm.Layout.X64.Build.S2BWalksA_1
public import ProverAsm.Layout.X64.Build.S2BWalksA_2
public import ProverAsm.Layout.X64.Build.S2BWalksA_3

/-!
# `split_stack` (S2), its placements' scan: the scan's heads before the first stacked placement (`cA k`)

Each walk's leaves edges (`leafOkB`).

Each walk's check is its own declaration (in the four modules `S2BWalksA_j`), by the kernel in the fast form
(`walkOkB_of_F`); the family's check from its members (`all_lt_succ`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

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

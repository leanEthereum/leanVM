module

public import ProverAsm.Layout.X64.Build.S2BWalksP_0
public import ProverAsm.Layout.X64.Build.S2BWalksP_1
public import ProverAsm.Layout.X64.Build.S2BWalksP_2
public import ProverAsm.Layout.X64.Build.S2BWalksP_3

/-!
# `split_stack` (S2), its placements' scan: the pushes (`cP k`)

Each walk's leaves edges (`leafOkB`).

Each walk's check is its own declaration (in the four modules `S2BWalksP_j`), by the kernel in the fast form
(`walkOkB_of_F`); the family's check from its members (`all_lt_succ`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wP_ok : ∀ k : Fin 210, walkOkB (cP (k + 1)) (tgtP (k + 1)) = true := by
  have h : ∀ k < 210, walkOkB (cP (k + 1)) (tgtP (k + 1)) = true := by
    refine all_lt_succ ?_ wP_209_ok
    refine all_lt_succ ?_ wP_208_ok
    refine all_lt_succ ?_ wP_207_ok
    refine all_lt_succ ?_ wP_206_ok
    refine all_lt_succ ?_ wP_205_ok
    refine all_lt_succ ?_ wP_204_ok
    refine all_lt_succ ?_ wP_203_ok
    refine all_lt_succ ?_ wP_202_ok
    refine all_lt_succ ?_ wP_201_ok
    refine all_lt_succ ?_ wP_200_ok
    refine all_lt_succ ?_ wP_199_ok
    refine all_lt_succ ?_ wP_198_ok
    refine all_lt_succ ?_ wP_197_ok
    refine all_lt_succ ?_ wP_196_ok
    refine all_lt_succ ?_ wP_195_ok
    refine all_lt_succ ?_ wP_194_ok
    refine all_lt_succ ?_ wP_193_ok
    refine all_lt_succ ?_ wP_192_ok
    refine all_lt_succ ?_ wP_191_ok
    refine all_lt_succ ?_ wP_190_ok
    refine all_lt_succ ?_ wP_189_ok
    refine all_lt_succ ?_ wP_188_ok
    refine all_lt_succ ?_ wP_187_ok
    refine all_lt_succ ?_ wP_186_ok
    refine all_lt_succ ?_ wP_185_ok
    refine all_lt_succ ?_ wP_184_ok
    refine all_lt_succ ?_ wP_183_ok
    refine all_lt_succ ?_ wP_182_ok
    refine all_lt_succ ?_ wP_181_ok
    refine all_lt_succ ?_ wP_180_ok
    refine all_lt_succ ?_ wP_179_ok
    refine all_lt_succ ?_ wP_178_ok
    refine all_lt_succ ?_ wP_177_ok
    refine all_lt_succ ?_ wP_176_ok
    refine all_lt_succ ?_ wP_175_ok
    refine all_lt_succ ?_ wP_174_ok
    refine all_lt_succ ?_ wP_173_ok
    refine all_lt_succ ?_ wP_172_ok
    refine all_lt_succ ?_ wP_171_ok
    refine all_lt_succ ?_ wP_170_ok
    refine all_lt_succ ?_ wP_169_ok
    refine all_lt_succ ?_ wP_168_ok
    refine all_lt_succ ?_ wP_167_ok
    refine all_lt_succ ?_ wP_166_ok
    refine all_lt_succ ?_ wP_165_ok
    refine all_lt_succ ?_ wP_164_ok
    refine all_lt_succ ?_ wP_163_ok
    refine all_lt_succ ?_ wP_162_ok
    refine all_lt_succ ?_ wP_161_ok
    refine all_lt_succ ?_ wP_160_ok
    refine all_lt_succ ?_ wP_159_ok
    refine all_lt_succ ?_ wP_158_ok
    refine all_lt_succ ?_ wP_157_ok
    refine all_lt_succ ?_ wP_156_ok
    refine all_lt_succ ?_ wP_155_ok
    refine all_lt_succ ?_ wP_154_ok
    refine all_lt_succ ?_ wP_153_ok
    refine all_lt_succ ?_ wP_152_ok
    refine all_lt_succ ?_ wP_151_ok
    refine all_lt_succ ?_ wP_150_ok
    refine all_lt_succ ?_ wP_149_ok
    refine all_lt_succ ?_ wP_148_ok
    refine all_lt_succ ?_ wP_147_ok
    refine all_lt_succ ?_ wP_146_ok
    refine all_lt_succ ?_ wP_145_ok
    refine all_lt_succ ?_ wP_144_ok
    refine all_lt_succ ?_ wP_143_ok
    refine all_lt_succ ?_ wP_142_ok
    refine all_lt_succ ?_ wP_141_ok
    refine all_lt_succ ?_ wP_140_ok
    refine all_lt_succ ?_ wP_139_ok
    refine all_lt_succ ?_ wP_138_ok
    refine all_lt_succ ?_ wP_137_ok
    refine all_lt_succ ?_ wP_136_ok
    refine all_lt_succ ?_ wP_135_ok
    refine all_lt_succ ?_ wP_134_ok
    refine all_lt_succ ?_ wP_133_ok
    refine all_lt_succ ?_ wP_132_ok
    refine all_lt_succ ?_ wP_131_ok
    refine all_lt_succ ?_ wP_130_ok
    refine all_lt_succ ?_ wP_129_ok
    refine all_lt_succ ?_ wP_128_ok
    refine all_lt_succ ?_ wP_127_ok
    refine all_lt_succ ?_ wP_126_ok
    refine all_lt_succ ?_ wP_125_ok
    refine all_lt_succ ?_ wP_124_ok
    refine all_lt_succ ?_ wP_123_ok
    refine all_lt_succ ?_ wP_122_ok
    refine all_lt_succ ?_ wP_121_ok
    refine all_lt_succ ?_ wP_120_ok
    refine all_lt_succ ?_ wP_119_ok
    refine all_lt_succ ?_ wP_118_ok
    refine all_lt_succ ?_ wP_117_ok
    refine all_lt_succ ?_ wP_116_ok
    refine all_lt_succ ?_ wP_115_ok
    refine all_lt_succ ?_ wP_114_ok
    refine all_lt_succ ?_ wP_113_ok
    refine all_lt_succ ?_ wP_112_ok
    refine all_lt_succ ?_ wP_111_ok
    refine all_lt_succ ?_ wP_110_ok
    refine all_lt_succ ?_ wP_109_ok
    refine all_lt_succ ?_ wP_108_ok
    refine all_lt_succ ?_ wP_107_ok
    refine all_lt_succ ?_ wP_106_ok
    refine all_lt_succ ?_ wP_105_ok
    refine all_lt_succ ?_ wP_104_ok
    refine all_lt_succ ?_ wP_103_ok
    refine all_lt_succ ?_ wP_102_ok
    refine all_lt_succ ?_ wP_101_ok
    refine all_lt_succ ?_ wP_100_ok
    refine all_lt_succ ?_ wP_99_ok
    refine all_lt_succ ?_ wP_98_ok
    refine all_lt_succ ?_ wP_97_ok
    refine all_lt_succ ?_ wP_96_ok
    refine all_lt_succ ?_ wP_95_ok
    refine all_lt_succ ?_ wP_94_ok
    refine all_lt_succ ?_ wP_93_ok
    refine all_lt_succ ?_ wP_92_ok
    refine all_lt_succ ?_ wP_91_ok
    refine all_lt_succ ?_ wP_90_ok
    refine all_lt_succ ?_ wP_89_ok
    refine all_lt_succ ?_ wP_88_ok
    refine all_lt_succ ?_ wP_87_ok
    refine all_lt_succ ?_ wP_86_ok
    refine all_lt_succ ?_ wP_85_ok
    refine all_lt_succ ?_ wP_84_ok
    refine all_lt_succ ?_ wP_83_ok
    refine all_lt_succ ?_ wP_82_ok
    refine all_lt_succ ?_ wP_81_ok
    refine all_lt_succ ?_ wP_80_ok
    refine all_lt_succ ?_ wP_79_ok
    refine all_lt_succ ?_ wP_78_ok
    refine all_lt_succ ?_ wP_77_ok
    refine all_lt_succ ?_ wP_76_ok
    refine all_lt_succ ?_ wP_75_ok
    refine all_lt_succ ?_ wP_74_ok
    refine all_lt_succ ?_ wP_73_ok
    refine all_lt_succ ?_ wP_72_ok
    refine all_lt_succ ?_ wP_71_ok
    refine all_lt_succ ?_ wP_70_ok
    refine all_lt_succ ?_ wP_69_ok
    refine all_lt_succ ?_ wP_68_ok
    refine all_lt_succ ?_ wP_67_ok
    refine all_lt_succ ?_ wP_66_ok
    refine all_lt_succ ?_ wP_65_ok
    refine all_lt_succ ?_ wP_64_ok
    refine all_lt_succ ?_ wP_63_ok
    refine all_lt_succ ?_ wP_62_ok
    refine all_lt_succ ?_ wP_61_ok
    refine all_lt_succ ?_ wP_60_ok
    refine all_lt_succ ?_ wP_59_ok
    refine all_lt_succ ?_ wP_58_ok
    refine all_lt_succ ?_ wP_57_ok
    refine all_lt_succ ?_ wP_56_ok
    refine all_lt_succ ?_ wP_55_ok
    refine all_lt_succ ?_ wP_54_ok
    refine all_lt_succ ?_ wP_53_ok
    refine all_lt_succ ?_ wP_52_ok
    refine all_lt_succ ?_ wP_51_ok
    refine all_lt_succ ?_ wP_50_ok
    refine all_lt_succ ?_ wP_49_ok
    refine all_lt_succ ?_ wP_48_ok
    refine all_lt_succ ?_ wP_47_ok
    refine all_lt_succ ?_ wP_46_ok
    refine all_lt_succ ?_ wP_45_ok
    refine all_lt_succ ?_ wP_44_ok
    refine all_lt_succ ?_ wP_43_ok
    refine all_lt_succ ?_ wP_42_ok
    refine all_lt_succ ?_ wP_41_ok
    refine all_lt_succ ?_ wP_40_ok
    refine all_lt_succ ?_ wP_39_ok
    refine all_lt_succ ?_ wP_38_ok
    refine all_lt_succ ?_ wP_37_ok
    refine all_lt_succ ?_ wP_36_ok
    refine all_lt_succ ?_ wP_35_ok
    refine all_lt_succ ?_ wP_34_ok
    refine all_lt_succ ?_ wP_33_ok
    refine all_lt_succ ?_ wP_32_ok
    refine all_lt_succ ?_ wP_31_ok
    refine all_lt_succ ?_ wP_30_ok
    refine all_lt_succ ?_ wP_29_ok
    refine all_lt_succ ?_ wP_28_ok
    refine all_lt_succ ?_ wP_27_ok
    refine all_lt_succ ?_ wP_26_ok
    refine all_lt_succ ?_ wP_25_ok
    refine all_lt_succ ?_ wP_24_ok
    refine all_lt_succ ?_ wP_23_ok
    refine all_lt_succ ?_ wP_22_ok
    refine all_lt_succ ?_ wP_21_ok
    refine all_lt_succ ?_ wP_20_ok
    refine all_lt_succ ?_ wP_19_ok
    refine all_lt_succ ?_ wP_18_ok
    refine all_lt_succ ?_ wP_17_ok
    refine all_lt_succ ?_ wP_16_ok
    refine all_lt_succ ?_ wP_15_ok
    refine all_lt_succ ?_ wP_14_ok
    refine all_lt_succ ?_ wP_13_ok
    refine all_lt_succ ?_ wP_12_ok
    refine all_lt_succ ?_ wP_11_ok
    refine all_lt_succ ?_ wP_10_ok
    refine all_lt_succ ?_ wP_9_ok
    refine all_lt_succ ?_ wP_8_ok
    refine all_lt_succ ?_ wP_7_ok
    refine all_lt_succ ?_ wP_6_ok
    refine all_lt_succ ?_ wP_5_ok
    refine all_lt_succ ?_ wP_4_ok
    refine all_lt_succ ?_ wP_3_ok
    refine all_lt_succ ?_ wP_2_ok
    refine all_lt_succ ?_ wP_1_ok
    refine all_lt_succ ?_ wP_0_ok
    exact all_lt_zero
  exact fun k => h k k.2

end

end ProverAsm.Layout.X64.Build

module

public import ProverAsm.Layout.X64.Build.S2BWalksBR_0
public import ProverAsm.Layout.X64.Build.S2BWalksBR_1
public import ProverAsm.Layout.X64.Build.S2BWalksBR_2
public import ProverAsm.Layout.X64.Build.S2BWalksBR_3

/-!
# `split_stack` (S2), its placements' scan: the pairs' `Vec` at `cB k`'s calls of `do_reserve_and_handle`

The family's check `fBR` on each member's walk (`walkB`), one declaration a member in the four modules
`S2BWalksBR_j`; the family's check from its members (`all_lt_succ`, the motive given).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wBR_ok : ∀ k : Fin 210, walkB (cB (k + 1)) fBR = true := by
  have h : ∀ k < 210, walkB (cB (k + 1)) fBR = true := by
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_209_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_208_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_207_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_206_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_205_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_204_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_203_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_202_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_201_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_200_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_199_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_198_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_197_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_196_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_195_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_194_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_193_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_192_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_191_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_190_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_189_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_188_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_187_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_186_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_185_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_184_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_183_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_182_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_181_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_180_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_179_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_178_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_177_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_176_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_175_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_174_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_173_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_172_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_171_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_170_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_169_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_168_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_167_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_166_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_165_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_164_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_163_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_162_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_161_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_160_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_159_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_158_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_157_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_156_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_155_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_154_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_153_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_152_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_151_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_150_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_149_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_148_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_147_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_146_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_145_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_144_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_143_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_142_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_141_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_140_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_139_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_138_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_137_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_136_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_135_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_134_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_133_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_132_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_131_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_130_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_129_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_128_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_127_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_126_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_125_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_124_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_123_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_122_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_121_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_120_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_119_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_118_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_117_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_116_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_115_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_114_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_113_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_112_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_111_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_110_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_109_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_108_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_107_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_106_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_105_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_104_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_103_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_102_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_101_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_100_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_99_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_98_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_97_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_96_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_95_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_94_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_93_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_92_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_91_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_90_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_89_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_88_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_87_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_86_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_85_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_84_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_83_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_82_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_81_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_80_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_79_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_78_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_77_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_76_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_75_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_74_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_73_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_72_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_71_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_70_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_69_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_68_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_67_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_66_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_65_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_64_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_63_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_62_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_61_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_60_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_59_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_58_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_57_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_56_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_55_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_54_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_53_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_52_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_51_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_50_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_49_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_48_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_47_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_46_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_45_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_44_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_43_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_42_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_41_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_40_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_39_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_38_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_37_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_36_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_35_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_34_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_33_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_32_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_31_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_30_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_29_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_28_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_27_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_26_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_25_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_24_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_23_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_22_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_21_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_20_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_19_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_18_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_17_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_16_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_15_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_14_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_13_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_12_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_11_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_10_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_9_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_8_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_7_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_6_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_5_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_4_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_3_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_2_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_1_ok
    refine all_lt_succ (P := fun k => walkB (cB (k + 1)) fBR = true) ?_ wBR_0_ok
    exact all_lt_zero
  exact fun k => h k k.2

end

end ProverAsm.Layout.X64.Build

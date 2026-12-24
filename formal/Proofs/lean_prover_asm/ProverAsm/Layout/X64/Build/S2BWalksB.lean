module

public import ProverAsm.Layout.X64.Build.S2BWalksB_0
public import ProverAsm.Layout.X64.Build.S2BWalksB_1
public import ProverAsm.Layout.X64.Build.S2BWalksB_2
public import ProverAsm.Layout.X64.Build.S2BWalksB_3

/-!
# `split_stack` (S2), its placements' scan: the scan's heads after the first stacked placement (`cB k`)

Each member's walk checked by the kernel for its leaves' edges and the family's check `fB` (`walkOkBG`), one
declaration a member in the four modules `S2BWalksB_j`; the family's check from its members (`all_lt_succ`, the
motive given, so that no step unifies a member's check). `walkOkB_of_G` gives `walkOkB` back.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wB_ok : ∀ k : Fin 210, walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true := by
  have h : ∀ k < 210, walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true := by
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_209_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_208_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_207_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_206_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_205_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_204_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_203_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_202_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_201_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_200_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_199_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_198_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_197_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_196_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_195_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_194_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_193_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_192_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_191_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_190_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_189_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_188_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_187_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_186_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_185_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_184_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_183_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_182_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_181_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_180_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_179_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_178_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_177_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_176_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_175_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_174_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_173_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_172_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_171_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_170_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_169_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_168_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_167_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_166_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_165_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_164_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_163_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_162_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_161_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_160_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_159_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_158_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_157_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_156_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_155_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_154_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_153_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_152_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_151_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_150_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_149_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_148_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_147_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_146_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_145_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_144_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_143_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_142_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_141_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_140_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_139_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_138_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_137_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_136_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_135_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_134_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_133_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_132_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_131_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_130_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_129_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_128_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_127_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_126_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_125_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_124_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_123_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_122_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_121_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_120_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_119_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_118_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_117_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_116_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_115_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_114_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_113_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_112_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_111_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_110_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_109_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_108_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_107_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_106_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_105_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_104_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_103_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_102_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_101_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_100_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_99_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_98_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_97_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_96_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_95_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_94_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_93_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_92_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_91_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_90_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_89_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_88_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_87_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_86_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_85_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_84_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_83_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_82_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_81_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_80_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_79_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_78_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_77_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_76_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_75_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_74_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_73_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_72_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_71_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_70_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_69_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_68_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_67_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_66_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_65_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_64_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_63_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_62_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_61_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_60_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_59_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_58_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_57_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_56_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_55_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_54_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_53_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_52_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_51_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_50_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_49_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_48_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_47_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_46_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_45_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_44_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_43_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_42_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_41_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_40_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_39_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_38_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_37_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_36_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_35_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_34_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_33_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_32_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_31_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_30_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_29_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_28_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_27_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_26_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_25_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_24_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_23_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_22_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_21_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_20_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_19_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_18_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_17_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_16_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_15_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_14_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_13_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_12_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_11_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_10_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_9_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_8_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_7_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_6_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_5_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_4_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_3_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_2_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_1_ok
    refine all_lt_succ (P := fun k => walkOkBG (cB (k + 1)) (tgtB (k + 1)) (fB (k + 1)) = true) ?_ wB_0_ok
    exact all_lt_zero
  exact fun k => h k k.2

end

end ProverAsm.Layout.X64.Build

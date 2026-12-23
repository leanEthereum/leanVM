module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2), its placements' scan: the first block's `malloc`'s returns (`cM1 k`)

The family's members 106 to 158; its check from its members (`all_lt_succ`) is `S2BWalksM1`'s.

Each walk's leaves edges (`leafOkB`).

Each walk's check is its own declaration, by the kernel in the fast form
(`walkOkB_of_F`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wM1_106_ok : walkOkB (cM1 106) (tgtM1 106) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_107_ok : walkOkB (cM1 107) (tgtM1 107) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_108_ok : walkOkB (cM1 108) (tgtM1 108) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_109_ok : walkOkB (cM1 109) (tgtM1 109) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_110_ok : walkOkB (cM1 110) (tgtM1 110) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_111_ok : walkOkB (cM1 111) (tgtM1 111) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_112_ok : walkOkB (cM1 112) (tgtM1 112) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_113_ok : walkOkB (cM1 113) (tgtM1 113) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_114_ok : walkOkB (cM1 114) (tgtM1 114) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_115_ok : walkOkB (cM1 115) (tgtM1 115) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_116_ok : walkOkB (cM1 116) (tgtM1 116) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_117_ok : walkOkB (cM1 117) (tgtM1 117) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_118_ok : walkOkB (cM1 118) (tgtM1 118) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_119_ok : walkOkB (cM1 119) (tgtM1 119) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_120_ok : walkOkB (cM1 120) (tgtM1 120) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_121_ok : walkOkB (cM1 121) (tgtM1 121) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_122_ok : walkOkB (cM1 122) (tgtM1 122) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_123_ok : walkOkB (cM1 123) (tgtM1 123) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_124_ok : walkOkB (cM1 124) (tgtM1 124) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_125_ok : walkOkB (cM1 125) (tgtM1 125) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_126_ok : walkOkB (cM1 126) (tgtM1 126) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_127_ok : walkOkB (cM1 127) (tgtM1 127) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_128_ok : walkOkB (cM1 128) (tgtM1 128) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_129_ok : walkOkB (cM1 129) (tgtM1 129) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_130_ok : walkOkB (cM1 130) (tgtM1 130) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_131_ok : walkOkB (cM1 131) (tgtM1 131) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_132_ok : walkOkB (cM1 132) (tgtM1 132) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_133_ok : walkOkB (cM1 133) (tgtM1 133) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_134_ok : walkOkB (cM1 134) (tgtM1 134) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_135_ok : walkOkB (cM1 135) (tgtM1 135) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_136_ok : walkOkB (cM1 136) (tgtM1 136) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_137_ok : walkOkB (cM1 137) (tgtM1 137) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_138_ok : walkOkB (cM1 138) (tgtM1 138) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_139_ok : walkOkB (cM1 139) (tgtM1 139) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_140_ok : walkOkB (cM1 140) (tgtM1 140) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_141_ok : walkOkB (cM1 141) (tgtM1 141) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_142_ok : walkOkB (cM1 142) (tgtM1 142) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_143_ok : walkOkB (cM1 143) (tgtM1 143) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_144_ok : walkOkB (cM1 144) (tgtM1 144) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_145_ok : walkOkB (cM1 145) (tgtM1 145) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_146_ok : walkOkB (cM1 146) (tgtM1 146) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_147_ok : walkOkB (cM1 147) (tgtM1 147) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_148_ok : walkOkB (cM1 148) (tgtM1 148) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_149_ok : walkOkB (cM1 149) (tgtM1 149) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_150_ok : walkOkB (cM1 150) (tgtM1 150) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_151_ok : walkOkB (cM1 151) (tgtM1 151) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_152_ok : walkOkB (cM1 152) (tgtM1 152) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_153_ok : walkOkB (cM1 153) (tgtM1 153) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_154_ok : walkOkB (cM1 154) (tgtM1 154) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_155_ok : walkOkB (cM1 155) (tgtM1 155) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_156_ok : walkOkB (cM1 156) (tgtM1 156) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_157_ok : walkOkB (cM1 157) (tgtM1 157) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_158_ok : walkOkB (cM1 158) (tgtM1 158) = true :=
  walkOkB_of_F (by decide +kernel)

end

end ProverAsm.Layout.X64.Build

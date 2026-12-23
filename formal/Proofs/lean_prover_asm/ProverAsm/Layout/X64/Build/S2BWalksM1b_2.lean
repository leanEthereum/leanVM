module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2), its placements' scan: the first block not null (`cM1b k`)

The family's members 106 to 158; its check from its members (`all_lt_succ`) is `S2BWalksM1b`'s.

Each walk's leaves edges (`leafOkB`).

Each walk's check is its own declaration, by the kernel in the fast form
(`walkOkB_of_F`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wM1b_106_ok : walkOkB (cM1b 106) (tgtM1b 106) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_107_ok : walkOkB (cM1b 107) (tgtM1b 107) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_108_ok : walkOkB (cM1b 108) (tgtM1b 108) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_109_ok : walkOkB (cM1b 109) (tgtM1b 109) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_110_ok : walkOkB (cM1b 110) (tgtM1b 110) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_111_ok : walkOkB (cM1b 111) (tgtM1b 111) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_112_ok : walkOkB (cM1b 112) (tgtM1b 112) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_113_ok : walkOkB (cM1b 113) (tgtM1b 113) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_114_ok : walkOkB (cM1b 114) (tgtM1b 114) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_115_ok : walkOkB (cM1b 115) (tgtM1b 115) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_116_ok : walkOkB (cM1b 116) (tgtM1b 116) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_117_ok : walkOkB (cM1b 117) (tgtM1b 117) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_118_ok : walkOkB (cM1b 118) (tgtM1b 118) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_119_ok : walkOkB (cM1b 119) (tgtM1b 119) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_120_ok : walkOkB (cM1b 120) (tgtM1b 120) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_121_ok : walkOkB (cM1b 121) (tgtM1b 121) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_122_ok : walkOkB (cM1b 122) (tgtM1b 122) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_123_ok : walkOkB (cM1b 123) (tgtM1b 123) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_124_ok : walkOkB (cM1b 124) (tgtM1b 124) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_125_ok : walkOkB (cM1b 125) (tgtM1b 125) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_126_ok : walkOkB (cM1b 126) (tgtM1b 126) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_127_ok : walkOkB (cM1b 127) (tgtM1b 127) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_128_ok : walkOkB (cM1b 128) (tgtM1b 128) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_129_ok : walkOkB (cM1b 129) (tgtM1b 129) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_130_ok : walkOkB (cM1b 130) (tgtM1b 130) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_131_ok : walkOkB (cM1b 131) (tgtM1b 131) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_132_ok : walkOkB (cM1b 132) (tgtM1b 132) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_133_ok : walkOkB (cM1b 133) (tgtM1b 133) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_134_ok : walkOkB (cM1b 134) (tgtM1b 134) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_135_ok : walkOkB (cM1b 135) (tgtM1b 135) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_136_ok : walkOkB (cM1b 136) (tgtM1b 136) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_137_ok : walkOkB (cM1b 137) (tgtM1b 137) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_138_ok : walkOkB (cM1b 138) (tgtM1b 138) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_139_ok : walkOkB (cM1b 139) (tgtM1b 139) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_140_ok : walkOkB (cM1b 140) (tgtM1b 140) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_141_ok : walkOkB (cM1b 141) (tgtM1b 141) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_142_ok : walkOkB (cM1b 142) (tgtM1b 142) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_143_ok : walkOkB (cM1b 143) (tgtM1b 143) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_144_ok : walkOkB (cM1b 144) (tgtM1b 144) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_145_ok : walkOkB (cM1b 145) (tgtM1b 145) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_146_ok : walkOkB (cM1b 146) (tgtM1b 146) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_147_ok : walkOkB (cM1b 147) (tgtM1b 147) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_148_ok : walkOkB (cM1b 148) (tgtM1b 148) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_149_ok : walkOkB (cM1b 149) (tgtM1b 149) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_150_ok : walkOkB (cM1b 150) (tgtM1b 150) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_151_ok : walkOkB (cM1b 151) (tgtM1b 151) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_152_ok : walkOkB (cM1b 152) (tgtM1b 152) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_153_ok : walkOkB (cM1b 153) (tgtM1b 153) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_154_ok : walkOkB (cM1b 154) (tgtM1b 154) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_155_ok : walkOkB (cM1b 155) (tgtM1b 155) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_156_ok : walkOkB (cM1b 156) (tgtM1b 156) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_157_ok : walkOkB (cM1b 157) (tgtM1b 157) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_158_ok : walkOkB (cM1b 158) (tgtM1b 158) = true :=
  walkOkB_of_F (by decide +kernel)

end

end ProverAsm.Layout.X64.Build

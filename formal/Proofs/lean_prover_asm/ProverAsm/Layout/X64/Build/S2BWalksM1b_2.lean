module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the first block not null (`cM1b k`)

The family's members 106 to 158; its check from its members (`all_lt_succ`) is `S2BWalksM1b`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fM1b` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wM1b_106_ok : walkOkBG (cM1b 106) (tgtM1b 106) (fM1b 106) = true := by
  decide +kernel
theorem wM1b_107_ok : walkOkBG (cM1b 107) (tgtM1b 107) (fM1b 107) = true := by
  decide +kernel
theorem wM1b_108_ok : walkOkBG (cM1b 108) (tgtM1b 108) (fM1b 108) = true := by
  decide +kernel
theorem wM1b_109_ok : walkOkBG (cM1b 109) (tgtM1b 109) (fM1b 109) = true := by
  decide +kernel
theorem wM1b_110_ok : walkOkBG (cM1b 110) (tgtM1b 110) (fM1b 110) = true := by
  decide +kernel
theorem wM1b_111_ok : walkOkBG (cM1b 111) (tgtM1b 111) (fM1b 111) = true := by
  decide +kernel
theorem wM1b_112_ok : walkOkBG (cM1b 112) (tgtM1b 112) (fM1b 112) = true := by
  decide +kernel
theorem wM1b_113_ok : walkOkBG (cM1b 113) (tgtM1b 113) (fM1b 113) = true := by
  decide +kernel
theorem wM1b_114_ok : walkOkBG (cM1b 114) (tgtM1b 114) (fM1b 114) = true := by
  decide +kernel
theorem wM1b_115_ok : walkOkBG (cM1b 115) (tgtM1b 115) (fM1b 115) = true := by
  decide +kernel
theorem wM1b_116_ok : walkOkBG (cM1b 116) (tgtM1b 116) (fM1b 116) = true := by
  decide +kernel
theorem wM1b_117_ok : walkOkBG (cM1b 117) (tgtM1b 117) (fM1b 117) = true := by
  decide +kernel
theorem wM1b_118_ok : walkOkBG (cM1b 118) (tgtM1b 118) (fM1b 118) = true := by
  decide +kernel
theorem wM1b_119_ok : walkOkBG (cM1b 119) (tgtM1b 119) (fM1b 119) = true := by
  decide +kernel
theorem wM1b_120_ok : walkOkBG (cM1b 120) (tgtM1b 120) (fM1b 120) = true := by
  decide +kernel
theorem wM1b_121_ok : walkOkBG (cM1b 121) (tgtM1b 121) (fM1b 121) = true := by
  decide +kernel
theorem wM1b_122_ok : walkOkBG (cM1b 122) (tgtM1b 122) (fM1b 122) = true := by
  decide +kernel
theorem wM1b_123_ok : walkOkBG (cM1b 123) (tgtM1b 123) (fM1b 123) = true := by
  decide +kernel
theorem wM1b_124_ok : walkOkBG (cM1b 124) (tgtM1b 124) (fM1b 124) = true := by
  decide +kernel
theorem wM1b_125_ok : walkOkBG (cM1b 125) (tgtM1b 125) (fM1b 125) = true := by
  decide +kernel
theorem wM1b_126_ok : walkOkBG (cM1b 126) (tgtM1b 126) (fM1b 126) = true := by
  decide +kernel
theorem wM1b_127_ok : walkOkBG (cM1b 127) (tgtM1b 127) (fM1b 127) = true := by
  decide +kernel
theorem wM1b_128_ok : walkOkBG (cM1b 128) (tgtM1b 128) (fM1b 128) = true := by
  decide +kernel
theorem wM1b_129_ok : walkOkBG (cM1b 129) (tgtM1b 129) (fM1b 129) = true := by
  decide +kernel
theorem wM1b_130_ok : walkOkBG (cM1b 130) (tgtM1b 130) (fM1b 130) = true := by
  decide +kernel
theorem wM1b_131_ok : walkOkBG (cM1b 131) (tgtM1b 131) (fM1b 131) = true := by
  decide +kernel
theorem wM1b_132_ok : walkOkBG (cM1b 132) (tgtM1b 132) (fM1b 132) = true := by
  decide +kernel
theorem wM1b_133_ok : walkOkBG (cM1b 133) (tgtM1b 133) (fM1b 133) = true := by
  decide +kernel
theorem wM1b_134_ok : walkOkBG (cM1b 134) (tgtM1b 134) (fM1b 134) = true := by
  decide +kernel
theorem wM1b_135_ok : walkOkBG (cM1b 135) (tgtM1b 135) (fM1b 135) = true := by
  decide +kernel
theorem wM1b_136_ok : walkOkBG (cM1b 136) (tgtM1b 136) (fM1b 136) = true := by
  decide +kernel
theorem wM1b_137_ok : walkOkBG (cM1b 137) (tgtM1b 137) (fM1b 137) = true := by
  decide +kernel
theorem wM1b_138_ok : walkOkBG (cM1b 138) (tgtM1b 138) (fM1b 138) = true := by
  decide +kernel
theorem wM1b_139_ok : walkOkBG (cM1b 139) (tgtM1b 139) (fM1b 139) = true := by
  decide +kernel
theorem wM1b_140_ok : walkOkBG (cM1b 140) (tgtM1b 140) (fM1b 140) = true := by
  decide +kernel
theorem wM1b_141_ok : walkOkBG (cM1b 141) (tgtM1b 141) (fM1b 141) = true := by
  decide +kernel
theorem wM1b_142_ok : walkOkBG (cM1b 142) (tgtM1b 142) (fM1b 142) = true := by
  decide +kernel
theorem wM1b_143_ok : walkOkBG (cM1b 143) (tgtM1b 143) (fM1b 143) = true := by
  decide +kernel
theorem wM1b_144_ok : walkOkBG (cM1b 144) (tgtM1b 144) (fM1b 144) = true := by
  decide +kernel
theorem wM1b_145_ok : walkOkBG (cM1b 145) (tgtM1b 145) (fM1b 145) = true := by
  decide +kernel
theorem wM1b_146_ok : walkOkBG (cM1b 146) (tgtM1b 146) (fM1b 146) = true := by
  decide +kernel
theorem wM1b_147_ok : walkOkBG (cM1b 147) (tgtM1b 147) (fM1b 147) = true := by
  decide +kernel
theorem wM1b_148_ok : walkOkBG (cM1b 148) (tgtM1b 148) (fM1b 148) = true := by
  decide +kernel
theorem wM1b_149_ok : walkOkBG (cM1b 149) (tgtM1b 149) (fM1b 149) = true := by
  decide +kernel
theorem wM1b_150_ok : walkOkBG (cM1b 150) (tgtM1b 150) (fM1b 150) = true := by
  decide +kernel
theorem wM1b_151_ok : walkOkBG (cM1b 151) (tgtM1b 151) (fM1b 151) = true := by
  decide +kernel
theorem wM1b_152_ok : walkOkBG (cM1b 152) (tgtM1b 152) (fM1b 152) = true := by
  decide +kernel
theorem wM1b_153_ok : walkOkBG (cM1b 153) (tgtM1b 153) (fM1b 153) = true := by
  decide +kernel
theorem wM1b_154_ok : walkOkBG (cM1b 154) (tgtM1b 154) (fM1b 154) = true := by
  decide +kernel
theorem wM1b_155_ok : walkOkBG (cM1b 155) (tgtM1b 155) (fM1b 155) = true := by
  decide +kernel
theorem wM1b_156_ok : walkOkBG (cM1b 156) (tgtM1b 156) (fM1b 156) = true := by
  decide +kernel
theorem wM1b_157_ok : walkOkBG (cM1b 157) (tgtM1b 157) (fM1b 157) = true := by
  decide +kernel
theorem wM1b_158_ok : walkOkBG (cM1b 158) (tgtM1b 158) (fM1b 158) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build

module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the first block's `malloc`'s returns (`cM1 k`)

The family's members 106 to 158; its check from its members (`all_lt_succ`) is `S2BWalksM1`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fM1` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wM1_106_ok : walkOkBG (cM1 106) (tgtM1 106) (fM1 106) = true := by
  decide +kernel
theorem wM1_107_ok : walkOkBG (cM1 107) (tgtM1 107) (fM1 107) = true := by
  decide +kernel
theorem wM1_108_ok : walkOkBG (cM1 108) (tgtM1 108) (fM1 108) = true := by
  decide +kernel
theorem wM1_109_ok : walkOkBG (cM1 109) (tgtM1 109) (fM1 109) = true := by
  decide +kernel
theorem wM1_110_ok : walkOkBG (cM1 110) (tgtM1 110) (fM1 110) = true := by
  decide +kernel
theorem wM1_111_ok : walkOkBG (cM1 111) (tgtM1 111) (fM1 111) = true := by
  decide +kernel
theorem wM1_112_ok : walkOkBG (cM1 112) (tgtM1 112) (fM1 112) = true := by
  decide +kernel
theorem wM1_113_ok : walkOkBG (cM1 113) (tgtM1 113) (fM1 113) = true := by
  decide +kernel
theorem wM1_114_ok : walkOkBG (cM1 114) (tgtM1 114) (fM1 114) = true := by
  decide +kernel
theorem wM1_115_ok : walkOkBG (cM1 115) (tgtM1 115) (fM1 115) = true := by
  decide +kernel
theorem wM1_116_ok : walkOkBG (cM1 116) (tgtM1 116) (fM1 116) = true := by
  decide +kernel
theorem wM1_117_ok : walkOkBG (cM1 117) (tgtM1 117) (fM1 117) = true := by
  decide +kernel
theorem wM1_118_ok : walkOkBG (cM1 118) (tgtM1 118) (fM1 118) = true := by
  decide +kernel
theorem wM1_119_ok : walkOkBG (cM1 119) (tgtM1 119) (fM1 119) = true := by
  decide +kernel
theorem wM1_120_ok : walkOkBG (cM1 120) (tgtM1 120) (fM1 120) = true := by
  decide +kernel
theorem wM1_121_ok : walkOkBG (cM1 121) (tgtM1 121) (fM1 121) = true := by
  decide +kernel
theorem wM1_122_ok : walkOkBG (cM1 122) (tgtM1 122) (fM1 122) = true := by
  decide +kernel
theorem wM1_123_ok : walkOkBG (cM1 123) (tgtM1 123) (fM1 123) = true := by
  decide +kernel
theorem wM1_124_ok : walkOkBG (cM1 124) (tgtM1 124) (fM1 124) = true := by
  decide +kernel
theorem wM1_125_ok : walkOkBG (cM1 125) (tgtM1 125) (fM1 125) = true := by
  decide +kernel
theorem wM1_126_ok : walkOkBG (cM1 126) (tgtM1 126) (fM1 126) = true := by
  decide +kernel
theorem wM1_127_ok : walkOkBG (cM1 127) (tgtM1 127) (fM1 127) = true := by
  decide +kernel
theorem wM1_128_ok : walkOkBG (cM1 128) (tgtM1 128) (fM1 128) = true := by
  decide +kernel
theorem wM1_129_ok : walkOkBG (cM1 129) (tgtM1 129) (fM1 129) = true := by
  decide +kernel
theorem wM1_130_ok : walkOkBG (cM1 130) (tgtM1 130) (fM1 130) = true := by
  decide +kernel
theorem wM1_131_ok : walkOkBG (cM1 131) (tgtM1 131) (fM1 131) = true := by
  decide +kernel
theorem wM1_132_ok : walkOkBG (cM1 132) (tgtM1 132) (fM1 132) = true := by
  decide +kernel
theorem wM1_133_ok : walkOkBG (cM1 133) (tgtM1 133) (fM1 133) = true := by
  decide +kernel
theorem wM1_134_ok : walkOkBG (cM1 134) (tgtM1 134) (fM1 134) = true := by
  decide +kernel
theorem wM1_135_ok : walkOkBG (cM1 135) (tgtM1 135) (fM1 135) = true := by
  decide +kernel
theorem wM1_136_ok : walkOkBG (cM1 136) (tgtM1 136) (fM1 136) = true := by
  decide +kernel
theorem wM1_137_ok : walkOkBG (cM1 137) (tgtM1 137) (fM1 137) = true := by
  decide +kernel
theorem wM1_138_ok : walkOkBG (cM1 138) (tgtM1 138) (fM1 138) = true := by
  decide +kernel
theorem wM1_139_ok : walkOkBG (cM1 139) (tgtM1 139) (fM1 139) = true := by
  decide +kernel
theorem wM1_140_ok : walkOkBG (cM1 140) (tgtM1 140) (fM1 140) = true := by
  decide +kernel
theorem wM1_141_ok : walkOkBG (cM1 141) (tgtM1 141) (fM1 141) = true := by
  decide +kernel
theorem wM1_142_ok : walkOkBG (cM1 142) (tgtM1 142) (fM1 142) = true := by
  decide +kernel
theorem wM1_143_ok : walkOkBG (cM1 143) (tgtM1 143) (fM1 143) = true := by
  decide +kernel
theorem wM1_144_ok : walkOkBG (cM1 144) (tgtM1 144) (fM1 144) = true := by
  decide +kernel
theorem wM1_145_ok : walkOkBG (cM1 145) (tgtM1 145) (fM1 145) = true := by
  decide +kernel
theorem wM1_146_ok : walkOkBG (cM1 146) (tgtM1 146) (fM1 146) = true := by
  decide +kernel
theorem wM1_147_ok : walkOkBG (cM1 147) (tgtM1 147) (fM1 147) = true := by
  decide +kernel
theorem wM1_148_ok : walkOkBG (cM1 148) (tgtM1 148) (fM1 148) = true := by
  decide +kernel
theorem wM1_149_ok : walkOkBG (cM1 149) (tgtM1 149) (fM1 149) = true := by
  decide +kernel
theorem wM1_150_ok : walkOkBG (cM1 150) (tgtM1 150) (fM1 150) = true := by
  decide +kernel
theorem wM1_151_ok : walkOkBG (cM1 151) (tgtM1 151) (fM1 151) = true := by
  decide +kernel
theorem wM1_152_ok : walkOkBG (cM1 152) (tgtM1 152) (fM1 152) = true := by
  decide +kernel
theorem wM1_153_ok : walkOkBG (cM1 153) (tgtM1 153) (fM1 153) = true := by
  decide +kernel
theorem wM1_154_ok : walkOkBG (cM1 154) (tgtM1 154) (fM1 154) = true := by
  decide +kernel
theorem wM1_155_ok : walkOkBG (cM1 155) (tgtM1 155) (fM1 155) = true := by
  decide +kernel
theorem wM1_156_ok : walkOkBG (cM1 156) (tgtM1 156) (fM1 156) = true := by
  decide +kernel
theorem wM1_157_ok : walkOkBG (cM1 157) (tgtM1 157) (fM1 157) = true := by
  decide +kernel
theorem wM1_158_ok : walkOkBG (cM1 158) (tgtM1 158) (fM1 158) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build

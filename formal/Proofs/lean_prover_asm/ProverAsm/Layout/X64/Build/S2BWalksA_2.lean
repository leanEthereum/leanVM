module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the scan's heads before the first stacked placement (`cA k`)

The family's members 106 to 158; its check from its members (`all_lt_succ`) is `S2BWalksA`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fA` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wA_106_ok : walkOkBG (cA 106) (tgtA 106) (fA 106) = true := by
  decide +kernel
theorem wA_107_ok : walkOkBG (cA 107) (tgtA 107) (fA 107) = true := by
  decide +kernel
theorem wA_108_ok : walkOkBG (cA 108) (tgtA 108) (fA 108) = true := by
  decide +kernel
theorem wA_109_ok : walkOkBG (cA 109) (tgtA 109) (fA 109) = true := by
  decide +kernel
theorem wA_110_ok : walkOkBG (cA 110) (tgtA 110) (fA 110) = true := by
  decide +kernel
theorem wA_111_ok : walkOkBG (cA 111) (tgtA 111) (fA 111) = true := by
  decide +kernel
theorem wA_112_ok : walkOkBG (cA 112) (tgtA 112) (fA 112) = true := by
  decide +kernel
theorem wA_113_ok : walkOkBG (cA 113) (tgtA 113) (fA 113) = true := by
  decide +kernel
theorem wA_114_ok : walkOkBG (cA 114) (tgtA 114) (fA 114) = true := by
  decide +kernel
theorem wA_115_ok : walkOkBG (cA 115) (tgtA 115) (fA 115) = true := by
  decide +kernel
theorem wA_116_ok : walkOkBG (cA 116) (tgtA 116) (fA 116) = true := by
  decide +kernel
theorem wA_117_ok : walkOkBG (cA 117) (tgtA 117) (fA 117) = true := by
  decide +kernel
theorem wA_118_ok : walkOkBG (cA 118) (tgtA 118) (fA 118) = true := by
  decide +kernel
theorem wA_119_ok : walkOkBG (cA 119) (tgtA 119) (fA 119) = true := by
  decide +kernel
theorem wA_120_ok : walkOkBG (cA 120) (tgtA 120) (fA 120) = true := by
  decide +kernel
theorem wA_121_ok : walkOkBG (cA 121) (tgtA 121) (fA 121) = true := by
  decide +kernel
theorem wA_122_ok : walkOkBG (cA 122) (tgtA 122) (fA 122) = true := by
  decide +kernel
theorem wA_123_ok : walkOkBG (cA 123) (tgtA 123) (fA 123) = true := by
  decide +kernel
theorem wA_124_ok : walkOkBG (cA 124) (tgtA 124) (fA 124) = true := by
  decide +kernel
theorem wA_125_ok : walkOkBG (cA 125) (tgtA 125) (fA 125) = true := by
  decide +kernel
theorem wA_126_ok : walkOkBG (cA 126) (tgtA 126) (fA 126) = true := by
  decide +kernel
theorem wA_127_ok : walkOkBG (cA 127) (tgtA 127) (fA 127) = true := by
  decide +kernel
theorem wA_128_ok : walkOkBG (cA 128) (tgtA 128) (fA 128) = true := by
  decide +kernel
theorem wA_129_ok : walkOkBG (cA 129) (tgtA 129) (fA 129) = true := by
  decide +kernel
theorem wA_130_ok : walkOkBG (cA 130) (tgtA 130) (fA 130) = true := by
  decide +kernel
theorem wA_131_ok : walkOkBG (cA 131) (tgtA 131) (fA 131) = true := by
  decide +kernel
theorem wA_132_ok : walkOkBG (cA 132) (tgtA 132) (fA 132) = true := by
  decide +kernel
theorem wA_133_ok : walkOkBG (cA 133) (tgtA 133) (fA 133) = true := by
  decide +kernel
theorem wA_134_ok : walkOkBG (cA 134) (tgtA 134) (fA 134) = true := by
  decide +kernel
theorem wA_135_ok : walkOkBG (cA 135) (tgtA 135) (fA 135) = true := by
  decide +kernel
theorem wA_136_ok : walkOkBG (cA 136) (tgtA 136) (fA 136) = true := by
  decide +kernel
theorem wA_137_ok : walkOkBG (cA 137) (tgtA 137) (fA 137) = true := by
  decide +kernel
theorem wA_138_ok : walkOkBG (cA 138) (tgtA 138) (fA 138) = true := by
  decide +kernel
theorem wA_139_ok : walkOkBG (cA 139) (tgtA 139) (fA 139) = true := by
  decide +kernel
theorem wA_140_ok : walkOkBG (cA 140) (tgtA 140) (fA 140) = true := by
  decide +kernel
theorem wA_141_ok : walkOkBG (cA 141) (tgtA 141) (fA 141) = true := by
  decide +kernel
theorem wA_142_ok : walkOkBG (cA 142) (tgtA 142) (fA 142) = true := by
  decide +kernel
theorem wA_143_ok : walkOkBG (cA 143) (tgtA 143) (fA 143) = true := by
  decide +kernel
theorem wA_144_ok : walkOkBG (cA 144) (tgtA 144) (fA 144) = true := by
  decide +kernel
theorem wA_145_ok : walkOkBG (cA 145) (tgtA 145) (fA 145) = true := by
  decide +kernel
theorem wA_146_ok : walkOkBG (cA 146) (tgtA 146) (fA 146) = true := by
  decide +kernel
theorem wA_147_ok : walkOkBG (cA 147) (tgtA 147) (fA 147) = true := by
  decide +kernel
theorem wA_148_ok : walkOkBG (cA 148) (tgtA 148) (fA 148) = true := by
  decide +kernel
theorem wA_149_ok : walkOkBG (cA 149) (tgtA 149) (fA 149) = true := by
  decide +kernel
theorem wA_150_ok : walkOkBG (cA 150) (tgtA 150) (fA 150) = true := by
  decide +kernel
theorem wA_151_ok : walkOkBG (cA 151) (tgtA 151) (fA 151) = true := by
  decide +kernel
theorem wA_152_ok : walkOkBG (cA 152) (tgtA 152) (fA 152) = true := by
  decide +kernel
theorem wA_153_ok : walkOkBG (cA 153) (tgtA 153) (fA 153) = true := by
  decide +kernel
theorem wA_154_ok : walkOkBG (cA 154) (tgtA 154) (fA 154) = true := by
  decide +kernel
theorem wA_155_ok : walkOkBG (cA 155) (tgtA 155) (fA 155) = true := by
  decide +kernel
theorem wA_156_ok : walkOkBG (cA 156) (tgtA 156) (fA 156) = true := by
  decide +kernel
theorem wA_157_ok : walkOkBG (cA 157) (tgtA 157) (fA 157) = true := by
  decide +kernel
theorem wA_158_ok : walkOkBG (cA 158) (tgtA 158) (fA 158) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build

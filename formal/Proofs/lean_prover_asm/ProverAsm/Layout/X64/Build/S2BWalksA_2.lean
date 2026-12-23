module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2), its placements' scan: the scan's heads before the first stacked placement (`cA k`)

The family's members 106 to 158; its check from its members (`all_lt_succ`) is `S2BWalksA`'s.

Each walk's leaves edges (`leafOkB`).

Each walk's check is its own declaration, by the kernel in the fast form
(`walkOkB_of_F`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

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

end

end ProverAsm.Layout.X64.Build

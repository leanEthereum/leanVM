module

public import ProverAsm.Layout.X64.Build.S2BChkR

/-!
# `split_stack` (S2), its placements' scan: the pairs' `Vec` at `cB k`'s calls of `do_reserve_and_handle`

The family's members 106 to 158; its check from its members (`all_lt_succ`) is `S2BWalksBR`'s. Each member's walk
checked by the kernel for `fBR` (`walkB`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wBR_106_ok : walkB (cB (106 + 1)) fBR = true := by
  decide +kernel
theorem wBR_107_ok : walkB (cB (107 + 1)) fBR = true := by
  decide +kernel
theorem wBR_108_ok : walkB (cB (108 + 1)) fBR = true := by
  decide +kernel
theorem wBR_109_ok : walkB (cB (109 + 1)) fBR = true := by
  decide +kernel
theorem wBR_110_ok : walkB (cB (110 + 1)) fBR = true := by
  decide +kernel
theorem wBR_111_ok : walkB (cB (111 + 1)) fBR = true := by
  decide +kernel
theorem wBR_112_ok : walkB (cB (112 + 1)) fBR = true := by
  decide +kernel
theorem wBR_113_ok : walkB (cB (113 + 1)) fBR = true := by
  decide +kernel
theorem wBR_114_ok : walkB (cB (114 + 1)) fBR = true := by
  decide +kernel
theorem wBR_115_ok : walkB (cB (115 + 1)) fBR = true := by
  decide +kernel
theorem wBR_116_ok : walkB (cB (116 + 1)) fBR = true := by
  decide +kernel
theorem wBR_117_ok : walkB (cB (117 + 1)) fBR = true := by
  decide +kernel
theorem wBR_118_ok : walkB (cB (118 + 1)) fBR = true := by
  decide +kernel
theorem wBR_119_ok : walkB (cB (119 + 1)) fBR = true := by
  decide +kernel
theorem wBR_120_ok : walkB (cB (120 + 1)) fBR = true := by
  decide +kernel
theorem wBR_121_ok : walkB (cB (121 + 1)) fBR = true := by
  decide +kernel
theorem wBR_122_ok : walkB (cB (122 + 1)) fBR = true := by
  decide +kernel
theorem wBR_123_ok : walkB (cB (123 + 1)) fBR = true := by
  decide +kernel
theorem wBR_124_ok : walkB (cB (124 + 1)) fBR = true := by
  decide +kernel
theorem wBR_125_ok : walkB (cB (125 + 1)) fBR = true := by
  decide +kernel
theorem wBR_126_ok : walkB (cB (126 + 1)) fBR = true := by
  decide +kernel
theorem wBR_127_ok : walkB (cB (127 + 1)) fBR = true := by
  decide +kernel
theorem wBR_128_ok : walkB (cB (128 + 1)) fBR = true := by
  decide +kernel
theorem wBR_129_ok : walkB (cB (129 + 1)) fBR = true := by
  decide +kernel
theorem wBR_130_ok : walkB (cB (130 + 1)) fBR = true := by
  decide +kernel
theorem wBR_131_ok : walkB (cB (131 + 1)) fBR = true := by
  decide +kernel
theorem wBR_132_ok : walkB (cB (132 + 1)) fBR = true := by
  decide +kernel
theorem wBR_133_ok : walkB (cB (133 + 1)) fBR = true := by
  decide +kernel
theorem wBR_134_ok : walkB (cB (134 + 1)) fBR = true := by
  decide +kernel
theorem wBR_135_ok : walkB (cB (135 + 1)) fBR = true := by
  decide +kernel
theorem wBR_136_ok : walkB (cB (136 + 1)) fBR = true := by
  decide +kernel
theorem wBR_137_ok : walkB (cB (137 + 1)) fBR = true := by
  decide +kernel
theorem wBR_138_ok : walkB (cB (138 + 1)) fBR = true := by
  decide +kernel
theorem wBR_139_ok : walkB (cB (139 + 1)) fBR = true := by
  decide +kernel
theorem wBR_140_ok : walkB (cB (140 + 1)) fBR = true := by
  decide +kernel
theorem wBR_141_ok : walkB (cB (141 + 1)) fBR = true := by
  decide +kernel
theorem wBR_142_ok : walkB (cB (142 + 1)) fBR = true := by
  decide +kernel
theorem wBR_143_ok : walkB (cB (143 + 1)) fBR = true := by
  decide +kernel
theorem wBR_144_ok : walkB (cB (144 + 1)) fBR = true := by
  decide +kernel
theorem wBR_145_ok : walkB (cB (145 + 1)) fBR = true := by
  decide +kernel
theorem wBR_146_ok : walkB (cB (146 + 1)) fBR = true := by
  decide +kernel
theorem wBR_147_ok : walkB (cB (147 + 1)) fBR = true := by
  decide +kernel
theorem wBR_148_ok : walkB (cB (148 + 1)) fBR = true := by
  decide +kernel
theorem wBR_149_ok : walkB (cB (149 + 1)) fBR = true := by
  decide +kernel
theorem wBR_150_ok : walkB (cB (150 + 1)) fBR = true := by
  decide +kernel
theorem wBR_151_ok : walkB (cB (151 + 1)) fBR = true := by
  decide +kernel
theorem wBR_152_ok : walkB (cB (152 + 1)) fBR = true := by
  decide +kernel
theorem wBR_153_ok : walkB (cB (153 + 1)) fBR = true := by
  decide +kernel
theorem wBR_154_ok : walkB (cB (154 + 1)) fBR = true := by
  decide +kernel
theorem wBR_155_ok : walkB (cB (155 + 1)) fBR = true := by
  decide +kernel
theorem wBR_156_ok : walkB (cB (156 + 1)) fBR = true := by
  decide +kernel
theorem wBR_157_ok : walkB (cB (157 + 1)) fBR = true := by
  decide +kernel
theorem wBR_158_ok : walkB (cB (158 + 1)) fBR = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build

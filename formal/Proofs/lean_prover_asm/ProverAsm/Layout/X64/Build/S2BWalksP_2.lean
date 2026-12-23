module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the pushes (`cP k`)

The family's members 106 to 158; its check from its members (`all_lt_succ`) is `S2BWalksP`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fP` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wP_106_ok : walkOkBG (cP (106 + 1)) (tgtP (106 + 1)) (fP (106 + 1)) = true := by
  decide +kernel
theorem wP_107_ok : walkOkBG (cP (107 + 1)) (tgtP (107 + 1)) (fP (107 + 1)) = true := by
  decide +kernel
theorem wP_108_ok : walkOkBG (cP (108 + 1)) (tgtP (108 + 1)) (fP (108 + 1)) = true := by
  decide +kernel
theorem wP_109_ok : walkOkBG (cP (109 + 1)) (tgtP (109 + 1)) (fP (109 + 1)) = true := by
  decide +kernel
theorem wP_110_ok : walkOkBG (cP (110 + 1)) (tgtP (110 + 1)) (fP (110 + 1)) = true := by
  decide +kernel
theorem wP_111_ok : walkOkBG (cP (111 + 1)) (tgtP (111 + 1)) (fP (111 + 1)) = true := by
  decide +kernel
theorem wP_112_ok : walkOkBG (cP (112 + 1)) (tgtP (112 + 1)) (fP (112 + 1)) = true := by
  decide +kernel
theorem wP_113_ok : walkOkBG (cP (113 + 1)) (tgtP (113 + 1)) (fP (113 + 1)) = true := by
  decide +kernel
theorem wP_114_ok : walkOkBG (cP (114 + 1)) (tgtP (114 + 1)) (fP (114 + 1)) = true := by
  decide +kernel
theorem wP_115_ok : walkOkBG (cP (115 + 1)) (tgtP (115 + 1)) (fP (115 + 1)) = true := by
  decide +kernel
theorem wP_116_ok : walkOkBG (cP (116 + 1)) (tgtP (116 + 1)) (fP (116 + 1)) = true := by
  decide +kernel
theorem wP_117_ok : walkOkBG (cP (117 + 1)) (tgtP (117 + 1)) (fP (117 + 1)) = true := by
  decide +kernel
theorem wP_118_ok : walkOkBG (cP (118 + 1)) (tgtP (118 + 1)) (fP (118 + 1)) = true := by
  decide +kernel
theorem wP_119_ok : walkOkBG (cP (119 + 1)) (tgtP (119 + 1)) (fP (119 + 1)) = true := by
  decide +kernel
theorem wP_120_ok : walkOkBG (cP (120 + 1)) (tgtP (120 + 1)) (fP (120 + 1)) = true := by
  decide +kernel
theorem wP_121_ok : walkOkBG (cP (121 + 1)) (tgtP (121 + 1)) (fP (121 + 1)) = true := by
  decide +kernel
theorem wP_122_ok : walkOkBG (cP (122 + 1)) (tgtP (122 + 1)) (fP (122 + 1)) = true := by
  decide +kernel
theorem wP_123_ok : walkOkBG (cP (123 + 1)) (tgtP (123 + 1)) (fP (123 + 1)) = true := by
  decide +kernel
theorem wP_124_ok : walkOkBG (cP (124 + 1)) (tgtP (124 + 1)) (fP (124 + 1)) = true := by
  decide +kernel
theorem wP_125_ok : walkOkBG (cP (125 + 1)) (tgtP (125 + 1)) (fP (125 + 1)) = true := by
  decide +kernel
theorem wP_126_ok : walkOkBG (cP (126 + 1)) (tgtP (126 + 1)) (fP (126 + 1)) = true := by
  decide +kernel
theorem wP_127_ok : walkOkBG (cP (127 + 1)) (tgtP (127 + 1)) (fP (127 + 1)) = true := by
  decide +kernel
theorem wP_128_ok : walkOkBG (cP (128 + 1)) (tgtP (128 + 1)) (fP (128 + 1)) = true := by
  decide +kernel
theorem wP_129_ok : walkOkBG (cP (129 + 1)) (tgtP (129 + 1)) (fP (129 + 1)) = true := by
  decide +kernel
theorem wP_130_ok : walkOkBG (cP (130 + 1)) (tgtP (130 + 1)) (fP (130 + 1)) = true := by
  decide +kernel
theorem wP_131_ok : walkOkBG (cP (131 + 1)) (tgtP (131 + 1)) (fP (131 + 1)) = true := by
  decide +kernel
theorem wP_132_ok : walkOkBG (cP (132 + 1)) (tgtP (132 + 1)) (fP (132 + 1)) = true := by
  decide +kernel
theorem wP_133_ok : walkOkBG (cP (133 + 1)) (tgtP (133 + 1)) (fP (133 + 1)) = true := by
  decide +kernel
theorem wP_134_ok : walkOkBG (cP (134 + 1)) (tgtP (134 + 1)) (fP (134 + 1)) = true := by
  decide +kernel
theorem wP_135_ok : walkOkBG (cP (135 + 1)) (tgtP (135 + 1)) (fP (135 + 1)) = true := by
  decide +kernel
theorem wP_136_ok : walkOkBG (cP (136 + 1)) (tgtP (136 + 1)) (fP (136 + 1)) = true := by
  decide +kernel
theorem wP_137_ok : walkOkBG (cP (137 + 1)) (tgtP (137 + 1)) (fP (137 + 1)) = true := by
  decide +kernel
theorem wP_138_ok : walkOkBG (cP (138 + 1)) (tgtP (138 + 1)) (fP (138 + 1)) = true := by
  decide +kernel
theorem wP_139_ok : walkOkBG (cP (139 + 1)) (tgtP (139 + 1)) (fP (139 + 1)) = true := by
  decide +kernel
theorem wP_140_ok : walkOkBG (cP (140 + 1)) (tgtP (140 + 1)) (fP (140 + 1)) = true := by
  decide +kernel
theorem wP_141_ok : walkOkBG (cP (141 + 1)) (tgtP (141 + 1)) (fP (141 + 1)) = true := by
  decide +kernel
theorem wP_142_ok : walkOkBG (cP (142 + 1)) (tgtP (142 + 1)) (fP (142 + 1)) = true := by
  decide +kernel
theorem wP_143_ok : walkOkBG (cP (143 + 1)) (tgtP (143 + 1)) (fP (143 + 1)) = true := by
  decide +kernel
theorem wP_144_ok : walkOkBG (cP (144 + 1)) (tgtP (144 + 1)) (fP (144 + 1)) = true := by
  decide +kernel
theorem wP_145_ok : walkOkBG (cP (145 + 1)) (tgtP (145 + 1)) (fP (145 + 1)) = true := by
  decide +kernel
theorem wP_146_ok : walkOkBG (cP (146 + 1)) (tgtP (146 + 1)) (fP (146 + 1)) = true := by
  decide +kernel
theorem wP_147_ok : walkOkBG (cP (147 + 1)) (tgtP (147 + 1)) (fP (147 + 1)) = true := by
  decide +kernel
theorem wP_148_ok : walkOkBG (cP (148 + 1)) (tgtP (148 + 1)) (fP (148 + 1)) = true := by
  decide +kernel
theorem wP_149_ok : walkOkBG (cP (149 + 1)) (tgtP (149 + 1)) (fP (149 + 1)) = true := by
  decide +kernel
theorem wP_150_ok : walkOkBG (cP (150 + 1)) (tgtP (150 + 1)) (fP (150 + 1)) = true := by
  decide +kernel
theorem wP_151_ok : walkOkBG (cP (151 + 1)) (tgtP (151 + 1)) (fP (151 + 1)) = true := by
  decide +kernel
theorem wP_152_ok : walkOkBG (cP (152 + 1)) (tgtP (152 + 1)) (fP (152 + 1)) = true := by
  decide +kernel
theorem wP_153_ok : walkOkBG (cP (153 + 1)) (tgtP (153 + 1)) (fP (153 + 1)) = true := by
  decide +kernel
theorem wP_154_ok : walkOkBG (cP (154 + 1)) (tgtP (154 + 1)) (fP (154 + 1)) = true := by
  decide +kernel
theorem wP_155_ok : walkOkBG (cP (155 + 1)) (tgtP (155 + 1)) (fP (155 + 1)) = true := by
  decide +kernel
theorem wP_156_ok : walkOkBG (cP (156 + 1)) (tgtP (156 + 1)) (fP (156 + 1)) = true := by
  decide +kernel
theorem wP_157_ok : walkOkBG (cP (157 + 1)) (tgtP (157 + 1)) (fP (157 + 1)) = true := by
  decide +kernel
theorem wP_158_ok : walkOkBG (cP (158 + 1)) (tgtP (158 + 1)) (fP (158 + 1)) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build

module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the scan's heads after the first stacked placement (`cB k`)

The family's members 106 to 158; its check from its members (`all_lt_succ`) is `S2BWalksB`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fB` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wB_106_ok : walkOkBG (cB (106 + 1)) (tgtB (106 + 1)) (fB (106 + 1)) = true := by
  decide +kernel
theorem wB_107_ok : walkOkBG (cB (107 + 1)) (tgtB (107 + 1)) (fB (107 + 1)) = true := by
  decide +kernel
theorem wB_108_ok : walkOkBG (cB (108 + 1)) (tgtB (108 + 1)) (fB (108 + 1)) = true := by
  decide +kernel
theorem wB_109_ok : walkOkBG (cB (109 + 1)) (tgtB (109 + 1)) (fB (109 + 1)) = true := by
  decide +kernel
theorem wB_110_ok : walkOkBG (cB (110 + 1)) (tgtB (110 + 1)) (fB (110 + 1)) = true := by
  decide +kernel
theorem wB_111_ok : walkOkBG (cB (111 + 1)) (tgtB (111 + 1)) (fB (111 + 1)) = true := by
  decide +kernel
theorem wB_112_ok : walkOkBG (cB (112 + 1)) (tgtB (112 + 1)) (fB (112 + 1)) = true := by
  decide +kernel
theorem wB_113_ok : walkOkBG (cB (113 + 1)) (tgtB (113 + 1)) (fB (113 + 1)) = true := by
  decide +kernel
theorem wB_114_ok : walkOkBG (cB (114 + 1)) (tgtB (114 + 1)) (fB (114 + 1)) = true := by
  decide +kernel
theorem wB_115_ok : walkOkBG (cB (115 + 1)) (tgtB (115 + 1)) (fB (115 + 1)) = true := by
  decide +kernel
theorem wB_116_ok : walkOkBG (cB (116 + 1)) (tgtB (116 + 1)) (fB (116 + 1)) = true := by
  decide +kernel
theorem wB_117_ok : walkOkBG (cB (117 + 1)) (tgtB (117 + 1)) (fB (117 + 1)) = true := by
  decide +kernel
theorem wB_118_ok : walkOkBG (cB (118 + 1)) (tgtB (118 + 1)) (fB (118 + 1)) = true := by
  decide +kernel
theorem wB_119_ok : walkOkBG (cB (119 + 1)) (tgtB (119 + 1)) (fB (119 + 1)) = true := by
  decide +kernel
theorem wB_120_ok : walkOkBG (cB (120 + 1)) (tgtB (120 + 1)) (fB (120 + 1)) = true := by
  decide +kernel
theorem wB_121_ok : walkOkBG (cB (121 + 1)) (tgtB (121 + 1)) (fB (121 + 1)) = true := by
  decide +kernel
theorem wB_122_ok : walkOkBG (cB (122 + 1)) (tgtB (122 + 1)) (fB (122 + 1)) = true := by
  decide +kernel
theorem wB_123_ok : walkOkBG (cB (123 + 1)) (tgtB (123 + 1)) (fB (123 + 1)) = true := by
  decide +kernel
theorem wB_124_ok : walkOkBG (cB (124 + 1)) (tgtB (124 + 1)) (fB (124 + 1)) = true := by
  decide +kernel
theorem wB_125_ok : walkOkBG (cB (125 + 1)) (tgtB (125 + 1)) (fB (125 + 1)) = true := by
  decide +kernel
theorem wB_126_ok : walkOkBG (cB (126 + 1)) (tgtB (126 + 1)) (fB (126 + 1)) = true := by
  decide +kernel
theorem wB_127_ok : walkOkBG (cB (127 + 1)) (tgtB (127 + 1)) (fB (127 + 1)) = true := by
  decide +kernel
theorem wB_128_ok : walkOkBG (cB (128 + 1)) (tgtB (128 + 1)) (fB (128 + 1)) = true := by
  decide +kernel
theorem wB_129_ok : walkOkBG (cB (129 + 1)) (tgtB (129 + 1)) (fB (129 + 1)) = true := by
  decide +kernel
theorem wB_130_ok : walkOkBG (cB (130 + 1)) (tgtB (130 + 1)) (fB (130 + 1)) = true := by
  decide +kernel
theorem wB_131_ok : walkOkBG (cB (131 + 1)) (tgtB (131 + 1)) (fB (131 + 1)) = true := by
  decide +kernel
theorem wB_132_ok : walkOkBG (cB (132 + 1)) (tgtB (132 + 1)) (fB (132 + 1)) = true := by
  decide +kernel
theorem wB_133_ok : walkOkBG (cB (133 + 1)) (tgtB (133 + 1)) (fB (133 + 1)) = true := by
  decide +kernel
theorem wB_134_ok : walkOkBG (cB (134 + 1)) (tgtB (134 + 1)) (fB (134 + 1)) = true := by
  decide +kernel
theorem wB_135_ok : walkOkBG (cB (135 + 1)) (tgtB (135 + 1)) (fB (135 + 1)) = true := by
  decide +kernel
theorem wB_136_ok : walkOkBG (cB (136 + 1)) (tgtB (136 + 1)) (fB (136 + 1)) = true := by
  decide +kernel
theorem wB_137_ok : walkOkBG (cB (137 + 1)) (tgtB (137 + 1)) (fB (137 + 1)) = true := by
  decide +kernel
theorem wB_138_ok : walkOkBG (cB (138 + 1)) (tgtB (138 + 1)) (fB (138 + 1)) = true := by
  decide +kernel
theorem wB_139_ok : walkOkBG (cB (139 + 1)) (tgtB (139 + 1)) (fB (139 + 1)) = true := by
  decide +kernel
theorem wB_140_ok : walkOkBG (cB (140 + 1)) (tgtB (140 + 1)) (fB (140 + 1)) = true := by
  decide +kernel
theorem wB_141_ok : walkOkBG (cB (141 + 1)) (tgtB (141 + 1)) (fB (141 + 1)) = true := by
  decide +kernel
theorem wB_142_ok : walkOkBG (cB (142 + 1)) (tgtB (142 + 1)) (fB (142 + 1)) = true := by
  decide +kernel
theorem wB_143_ok : walkOkBG (cB (143 + 1)) (tgtB (143 + 1)) (fB (143 + 1)) = true := by
  decide +kernel
theorem wB_144_ok : walkOkBG (cB (144 + 1)) (tgtB (144 + 1)) (fB (144 + 1)) = true := by
  decide +kernel
theorem wB_145_ok : walkOkBG (cB (145 + 1)) (tgtB (145 + 1)) (fB (145 + 1)) = true := by
  decide +kernel
theorem wB_146_ok : walkOkBG (cB (146 + 1)) (tgtB (146 + 1)) (fB (146 + 1)) = true := by
  decide +kernel
theorem wB_147_ok : walkOkBG (cB (147 + 1)) (tgtB (147 + 1)) (fB (147 + 1)) = true := by
  decide +kernel
theorem wB_148_ok : walkOkBG (cB (148 + 1)) (tgtB (148 + 1)) (fB (148 + 1)) = true := by
  decide +kernel
theorem wB_149_ok : walkOkBG (cB (149 + 1)) (tgtB (149 + 1)) (fB (149 + 1)) = true := by
  decide +kernel
theorem wB_150_ok : walkOkBG (cB (150 + 1)) (tgtB (150 + 1)) (fB (150 + 1)) = true := by
  decide +kernel
theorem wB_151_ok : walkOkBG (cB (151 + 1)) (tgtB (151 + 1)) (fB (151 + 1)) = true := by
  decide +kernel
theorem wB_152_ok : walkOkBG (cB (152 + 1)) (tgtB (152 + 1)) (fB (152 + 1)) = true := by
  decide +kernel
theorem wB_153_ok : walkOkBG (cB (153 + 1)) (tgtB (153 + 1)) (fB (153 + 1)) = true := by
  decide +kernel
theorem wB_154_ok : walkOkBG (cB (154 + 1)) (tgtB (154 + 1)) (fB (154 + 1)) = true := by
  decide +kernel
theorem wB_155_ok : walkOkBG (cB (155 + 1)) (tgtB (155 + 1)) (fB (155 + 1)) = true := by
  decide +kernel
theorem wB_156_ok : walkOkBG (cB (156 + 1)) (tgtB (156 + 1)) (fB (156 + 1)) = true := by
  decide +kernel
theorem wB_157_ok : walkOkBG (cB (157 + 1)) (tgtB (157 + 1)) (fB (157 + 1)) = true := by
  decide +kernel
theorem wB_158_ok : walkOkBG (cB (158 + 1)) (tgtB (158 + 1)) (fB (158 + 1)) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build

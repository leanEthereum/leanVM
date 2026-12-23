module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the growths' returns (`cRv k`)

The family's members 106 to 158; its check from its members (`all_lt_succ`) is `S2BWalksRv`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fRv` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wRv_106_ok : walkOkBG (cRv (106 + 1)) (tgtRv (106 + 1)) (fRv (106 + 1)) = true := by
  decide +kernel
theorem wRv_107_ok : walkOkBG (cRv (107 + 1)) (tgtRv (107 + 1)) (fRv (107 + 1)) = true := by
  decide +kernel
theorem wRv_108_ok : walkOkBG (cRv (108 + 1)) (tgtRv (108 + 1)) (fRv (108 + 1)) = true := by
  decide +kernel
theorem wRv_109_ok : walkOkBG (cRv (109 + 1)) (tgtRv (109 + 1)) (fRv (109 + 1)) = true := by
  decide +kernel
theorem wRv_110_ok : walkOkBG (cRv (110 + 1)) (tgtRv (110 + 1)) (fRv (110 + 1)) = true := by
  decide +kernel
theorem wRv_111_ok : walkOkBG (cRv (111 + 1)) (tgtRv (111 + 1)) (fRv (111 + 1)) = true := by
  decide +kernel
theorem wRv_112_ok : walkOkBG (cRv (112 + 1)) (tgtRv (112 + 1)) (fRv (112 + 1)) = true := by
  decide +kernel
theorem wRv_113_ok : walkOkBG (cRv (113 + 1)) (tgtRv (113 + 1)) (fRv (113 + 1)) = true := by
  decide +kernel
theorem wRv_114_ok : walkOkBG (cRv (114 + 1)) (tgtRv (114 + 1)) (fRv (114 + 1)) = true := by
  decide +kernel
theorem wRv_115_ok : walkOkBG (cRv (115 + 1)) (tgtRv (115 + 1)) (fRv (115 + 1)) = true := by
  decide +kernel
theorem wRv_116_ok : walkOkBG (cRv (116 + 1)) (tgtRv (116 + 1)) (fRv (116 + 1)) = true := by
  decide +kernel
theorem wRv_117_ok : walkOkBG (cRv (117 + 1)) (tgtRv (117 + 1)) (fRv (117 + 1)) = true := by
  decide +kernel
theorem wRv_118_ok : walkOkBG (cRv (118 + 1)) (tgtRv (118 + 1)) (fRv (118 + 1)) = true := by
  decide +kernel
theorem wRv_119_ok : walkOkBG (cRv (119 + 1)) (tgtRv (119 + 1)) (fRv (119 + 1)) = true := by
  decide +kernel
theorem wRv_120_ok : walkOkBG (cRv (120 + 1)) (tgtRv (120 + 1)) (fRv (120 + 1)) = true := by
  decide +kernel
theorem wRv_121_ok : walkOkBG (cRv (121 + 1)) (tgtRv (121 + 1)) (fRv (121 + 1)) = true := by
  decide +kernel
theorem wRv_122_ok : walkOkBG (cRv (122 + 1)) (tgtRv (122 + 1)) (fRv (122 + 1)) = true := by
  decide +kernel
theorem wRv_123_ok : walkOkBG (cRv (123 + 1)) (tgtRv (123 + 1)) (fRv (123 + 1)) = true := by
  decide +kernel
theorem wRv_124_ok : walkOkBG (cRv (124 + 1)) (tgtRv (124 + 1)) (fRv (124 + 1)) = true := by
  decide +kernel
theorem wRv_125_ok : walkOkBG (cRv (125 + 1)) (tgtRv (125 + 1)) (fRv (125 + 1)) = true := by
  decide +kernel
theorem wRv_126_ok : walkOkBG (cRv (126 + 1)) (tgtRv (126 + 1)) (fRv (126 + 1)) = true := by
  decide +kernel
theorem wRv_127_ok : walkOkBG (cRv (127 + 1)) (tgtRv (127 + 1)) (fRv (127 + 1)) = true := by
  decide +kernel
theorem wRv_128_ok : walkOkBG (cRv (128 + 1)) (tgtRv (128 + 1)) (fRv (128 + 1)) = true := by
  decide +kernel
theorem wRv_129_ok : walkOkBG (cRv (129 + 1)) (tgtRv (129 + 1)) (fRv (129 + 1)) = true := by
  decide +kernel
theorem wRv_130_ok : walkOkBG (cRv (130 + 1)) (tgtRv (130 + 1)) (fRv (130 + 1)) = true := by
  decide +kernel
theorem wRv_131_ok : walkOkBG (cRv (131 + 1)) (tgtRv (131 + 1)) (fRv (131 + 1)) = true := by
  decide +kernel
theorem wRv_132_ok : walkOkBG (cRv (132 + 1)) (tgtRv (132 + 1)) (fRv (132 + 1)) = true := by
  decide +kernel
theorem wRv_133_ok : walkOkBG (cRv (133 + 1)) (tgtRv (133 + 1)) (fRv (133 + 1)) = true := by
  decide +kernel
theorem wRv_134_ok : walkOkBG (cRv (134 + 1)) (tgtRv (134 + 1)) (fRv (134 + 1)) = true := by
  decide +kernel
theorem wRv_135_ok : walkOkBG (cRv (135 + 1)) (tgtRv (135 + 1)) (fRv (135 + 1)) = true := by
  decide +kernel
theorem wRv_136_ok : walkOkBG (cRv (136 + 1)) (tgtRv (136 + 1)) (fRv (136 + 1)) = true := by
  decide +kernel
theorem wRv_137_ok : walkOkBG (cRv (137 + 1)) (tgtRv (137 + 1)) (fRv (137 + 1)) = true := by
  decide +kernel
theorem wRv_138_ok : walkOkBG (cRv (138 + 1)) (tgtRv (138 + 1)) (fRv (138 + 1)) = true := by
  decide +kernel
theorem wRv_139_ok : walkOkBG (cRv (139 + 1)) (tgtRv (139 + 1)) (fRv (139 + 1)) = true := by
  decide +kernel
theorem wRv_140_ok : walkOkBG (cRv (140 + 1)) (tgtRv (140 + 1)) (fRv (140 + 1)) = true := by
  decide +kernel
theorem wRv_141_ok : walkOkBG (cRv (141 + 1)) (tgtRv (141 + 1)) (fRv (141 + 1)) = true := by
  decide +kernel
theorem wRv_142_ok : walkOkBG (cRv (142 + 1)) (tgtRv (142 + 1)) (fRv (142 + 1)) = true := by
  decide +kernel
theorem wRv_143_ok : walkOkBG (cRv (143 + 1)) (tgtRv (143 + 1)) (fRv (143 + 1)) = true := by
  decide +kernel
theorem wRv_144_ok : walkOkBG (cRv (144 + 1)) (tgtRv (144 + 1)) (fRv (144 + 1)) = true := by
  decide +kernel
theorem wRv_145_ok : walkOkBG (cRv (145 + 1)) (tgtRv (145 + 1)) (fRv (145 + 1)) = true := by
  decide +kernel
theorem wRv_146_ok : walkOkBG (cRv (146 + 1)) (tgtRv (146 + 1)) (fRv (146 + 1)) = true := by
  decide +kernel
theorem wRv_147_ok : walkOkBG (cRv (147 + 1)) (tgtRv (147 + 1)) (fRv (147 + 1)) = true := by
  decide +kernel
theorem wRv_148_ok : walkOkBG (cRv (148 + 1)) (tgtRv (148 + 1)) (fRv (148 + 1)) = true := by
  decide +kernel
theorem wRv_149_ok : walkOkBG (cRv (149 + 1)) (tgtRv (149 + 1)) (fRv (149 + 1)) = true := by
  decide +kernel
theorem wRv_150_ok : walkOkBG (cRv (150 + 1)) (tgtRv (150 + 1)) (fRv (150 + 1)) = true := by
  decide +kernel
theorem wRv_151_ok : walkOkBG (cRv (151 + 1)) (tgtRv (151 + 1)) (fRv (151 + 1)) = true := by
  decide +kernel
theorem wRv_152_ok : walkOkBG (cRv (152 + 1)) (tgtRv (152 + 1)) (fRv (152 + 1)) = true := by
  decide +kernel
theorem wRv_153_ok : walkOkBG (cRv (153 + 1)) (tgtRv (153 + 1)) (fRv (153 + 1)) = true := by
  decide +kernel
theorem wRv_154_ok : walkOkBG (cRv (154 + 1)) (tgtRv (154 + 1)) (fRv (154 + 1)) = true := by
  decide +kernel
theorem wRv_155_ok : walkOkBG (cRv (155 + 1)) (tgtRv (155 + 1)) (fRv (155 + 1)) = true := by
  decide +kernel
theorem wRv_156_ok : walkOkBG (cRv (156 + 1)) (tgtRv (156 + 1)) (fRv (156 + 1)) = true := by
  decide +kernel
theorem wRv_157_ok : walkOkBG (cRv (157 + 1)) (tgtRv (157 + 1)) (fRv (157 + 1)) = true := by
  decide +kernel
theorem wRv_158_ok : walkOkBG (cRv (158 + 1)) (tgtRv (158 + 1)) (fRv (158 + 1)) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build

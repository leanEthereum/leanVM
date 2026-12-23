module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2), its placements' scan: the scan's heads after the first stacked placement (`cB k`)

The family's members 106 to 158; its check from its members (`all_lt_succ`) is `S2BWalksB`'s.

Each walk's leaves edges (`leafOkB`).

Each walk's check is its own declaration, by the kernel in the fast form
(`walkOkB_of_F`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wB_106_ok : walkOkB (cB (106 + 1)) (tgtB (106 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_107_ok : walkOkB (cB (107 + 1)) (tgtB (107 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_108_ok : walkOkB (cB (108 + 1)) (tgtB (108 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_109_ok : walkOkB (cB (109 + 1)) (tgtB (109 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_110_ok : walkOkB (cB (110 + 1)) (tgtB (110 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_111_ok : walkOkB (cB (111 + 1)) (tgtB (111 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_112_ok : walkOkB (cB (112 + 1)) (tgtB (112 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_113_ok : walkOkB (cB (113 + 1)) (tgtB (113 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_114_ok : walkOkB (cB (114 + 1)) (tgtB (114 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_115_ok : walkOkB (cB (115 + 1)) (tgtB (115 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_116_ok : walkOkB (cB (116 + 1)) (tgtB (116 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_117_ok : walkOkB (cB (117 + 1)) (tgtB (117 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_118_ok : walkOkB (cB (118 + 1)) (tgtB (118 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_119_ok : walkOkB (cB (119 + 1)) (tgtB (119 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_120_ok : walkOkB (cB (120 + 1)) (tgtB (120 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_121_ok : walkOkB (cB (121 + 1)) (tgtB (121 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_122_ok : walkOkB (cB (122 + 1)) (tgtB (122 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_123_ok : walkOkB (cB (123 + 1)) (tgtB (123 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_124_ok : walkOkB (cB (124 + 1)) (tgtB (124 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_125_ok : walkOkB (cB (125 + 1)) (tgtB (125 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_126_ok : walkOkB (cB (126 + 1)) (tgtB (126 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_127_ok : walkOkB (cB (127 + 1)) (tgtB (127 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_128_ok : walkOkB (cB (128 + 1)) (tgtB (128 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_129_ok : walkOkB (cB (129 + 1)) (tgtB (129 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_130_ok : walkOkB (cB (130 + 1)) (tgtB (130 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_131_ok : walkOkB (cB (131 + 1)) (tgtB (131 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_132_ok : walkOkB (cB (132 + 1)) (tgtB (132 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_133_ok : walkOkB (cB (133 + 1)) (tgtB (133 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_134_ok : walkOkB (cB (134 + 1)) (tgtB (134 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_135_ok : walkOkB (cB (135 + 1)) (tgtB (135 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_136_ok : walkOkB (cB (136 + 1)) (tgtB (136 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_137_ok : walkOkB (cB (137 + 1)) (tgtB (137 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_138_ok : walkOkB (cB (138 + 1)) (tgtB (138 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_139_ok : walkOkB (cB (139 + 1)) (tgtB (139 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_140_ok : walkOkB (cB (140 + 1)) (tgtB (140 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_141_ok : walkOkB (cB (141 + 1)) (tgtB (141 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_142_ok : walkOkB (cB (142 + 1)) (tgtB (142 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_143_ok : walkOkB (cB (143 + 1)) (tgtB (143 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_144_ok : walkOkB (cB (144 + 1)) (tgtB (144 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_145_ok : walkOkB (cB (145 + 1)) (tgtB (145 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_146_ok : walkOkB (cB (146 + 1)) (tgtB (146 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_147_ok : walkOkB (cB (147 + 1)) (tgtB (147 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_148_ok : walkOkB (cB (148 + 1)) (tgtB (148 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_149_ok : walkOkB (cB (149 + 1)) (tgtB (149 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_150_ok : walkOkB (cB (150 + 1)) (tgtB (150 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_151_ok : walkOkB (cB (151 + 1)) (tgtB (151 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_152_ok : walkOkB (cB (152 + 1)) (tgtB (152 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_153_ok : walkOkB (cB (153 + 1)) (tgtB (153 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_154_ok : walkOkB (cB (154 + 1)) (tgtB (154 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_155_ok : walkOkB (cB (155 + 1)) (tgtB (155 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_156_ok : walkOkB (cB (156 + 1)) (tgtB (156 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_157_ok : walkOkB (cB (157 + 1)) (tgtB (157 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_158_ok : walkOkB (cB (158 + 1)) (tgtB (158 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)

end

end ProverAsm.Layout.X64.Build

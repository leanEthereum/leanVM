module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2), its placements' scan: the pushes (`cP k`)

The family's members 106 to 158; its check from its members (`all_lt_succ`) is `S2BWalksP`'s.

Each walk's leaves edges (`leafOkB`).

Each walk's check is its own declaration, by the kernel in the fast form
(`walkOkB_of_F`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wP_106_ok : walkOkB (cP (106 + 1)) (tgtP (106 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_107_ok : walkOkB (cP (107 + 1)) (tgtP (107 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_108_ok : walkOkB (cP (108 + 1)) (tgtP (108 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_109_ok : walkOkB (cP (109 + 1)) (tgtP (109 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_110_ok : walkOkB (cP (110 + 1)) (tgtP (110 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_111_ok : walkOkB (cP (111 + 1)) (tgtP (111 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_112_ok : walkOkB (cP (112 + 1)) (tgtP (112 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_113_ok : walkOkB (cP (113 + 1)) (tgtP (113 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_114_ok : walkOkB (cP (114 + 1)) (tgtP (114 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_115_ok : walkOkB (cP (115 + 1)) (tgtP (115 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_116_ok : walkOkB (cP (116 + 1)) (tgtP (116 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_117_ok : walkOkB (cP (117 + 1)) (tgtP (117 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_118_ok : walkOkB (cP (118 + 1)) (tgtP (118 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_119_ok : walkOkB (cP (119 + 1)) (tgtP (119 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_120_ok : walkOkB (cP (120 + 1)) (tgtP (120 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_121_ok : walkOkB (cP (121 + 1)) (tgtP (121 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_122_ok : walkOkB (cP (122 + 1)) (tgtP (122 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_123_ok : walkOkB (cP (123 + 1)) (tgtP (123 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_124_ok : walkOkB (cP (124 + 1)) (tgtP (124 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_125_ok : walkOkB (cP (125 + 1)) (tgtP (125 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_126_ok : walkOkB (cP (126 + 1)) (tgtP (126 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_127_ok : walkOkB (cP (127 + 1)) (tgtP (127 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_128_ok : walkOkB (cP (128 + 1)) (tgtP (128 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_129_ok : walkOkB (cP (129 + 1)) (tgtP (129 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_130_ok : walkOkB (cP (130 + 1)) (tgtP (130 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_131_ok : walkOkB (cP (131 + 1)) (tgtP (131 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_132_ok : walkOkB (cP (132 + 1)) (tgtP (132 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_133_ok : walkOkB (cP (133 + 1)) (tgtP (133 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_134_ok : walkOkB (cP (134 + 1)) (tgtP (134 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_135_ok : walkOkB (cP (135 + 1)) (tgtP (135 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_136_ok : walkOkB (cP (136 + 1)) (tgtP (136 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_137_ok : walkOkB (cP (137 + 1)) (tgtP (137 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_138_ok : walkOkB (cP (138 + 1)) (tgtP (138 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_139_ok : walkOkB (cP (139 + 1)) (tgtP (139 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_140_ok : walkOkB (cP (140 + 1)) (tgtP (140 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_141_ok : walkOkB (cP (141 + 1)) (tgtP (141 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_142_ok : walkOkB (cP (142 + 1)) (tgtP (142 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_143_ok : walkOkB (cP (143 + 1)) (tgtP (143 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_144_ok : walkOkB (cP (144 + 1)) (tgtP (144 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_145_ok : walkOkB (cP (145 + 1)) (tgtP (145 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_146_ok : walkOkB (cP (146 + 1)) (tgtP (146 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_147_ok : walkOkB (cP (147 + 1)) (tgtP (147 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_148_ok : walkOkB (cP (148 + 1)) (tgtP (148 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_149_ok : walkOkB (cP (149 + 1)) (tgtP (149 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_150_ok : walkOkB (cP (150 + 1)) (tgtP (150 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_151_ok : walkOkB (cP (151 + 1)) (tgtP (151 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_152_ok : walkOkB (cP (152 + 1)) (tgtP (152 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_153_ok : walkOkB (cP (153 + 1)) (tgtP (153 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_154_ok : walkOkB (cP (154 + 1)) (tgtP (154 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_155_ok : walkOkB (cP (155 + 1)) (tgtP (155 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_156_ok : walkOkB (cP (156 + 1)) (tgtP (156 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_157_ok : walkOkB (cP (157 + 1)) (tgtP (157 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_158_ok : walkOkB (cP (158 + 1)) (tgtP (158 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)

end

end ProverAsm.Layout.X64.Build

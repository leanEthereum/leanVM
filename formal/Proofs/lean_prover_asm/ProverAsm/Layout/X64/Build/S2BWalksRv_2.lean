module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2), its placements' scan: the growths' returns (`cRv k`)

The family's members 106 to 158; its check from its members (`all_lt_succ`) is `S2BWalksRv`'s.

Each walk's leaves edges (`leafOkB`).

Each walk's check is its own declaration, by the kernel in the fast form
(`walkOkB_of_F`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wRv_106_ok : walkOkB (cRv (106 + 1)) (tgtRv (106 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_107_ok : walkOkB (cRv (107 + 1)) (tgtRv (107 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_108_ok : walkOkB (cRv (108 + 1)) (tgtRv (108 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_109_ok : walkOkB (cRv (109 + 1)) (tgtRv (109 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_110_ok : walkOkB (cRv (110 + 1)) (tgtRv (110 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_111_ok : walkOkB (cRv (111 + 1)) (tgtRv (111 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_112_ok : walkOkB (cRv (112 + 1)) (tgtRv (112 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_113_ok : walkOkB (cRv (113 + 1)) (tgtRv (113 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_114_ok : walkOkB (cRv (114 + 1)) (tgtRv (114 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_115_ok : walkOkB (cRv (115 + 1)) (tgtRv (115 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_116_ok : walkOkB (cRv (116 + 1)) (tgtRv (116 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_117_ok : walkOkB (cRv (117 + 1)) (tgtRv (117 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_118_ok : walkOkB (cRv (118 + 1)) (tgtRv (118 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_119_ok : walkOkB (cRv (119 + 1)) (tgtRv (119 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_120_ok : walkOkB (cRv (120 + 1)) (tgtRv (120 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_121_ok : walkOkB (cRv (121 + 1)) (tgtRv (121 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_122_ok : walkOkB (cRv (122 + 1)) (tgtRv (122 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_123_ok : walkOkB (cRv (123 + 1)) (tgtRv (123 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_124_ok : walkOkB (cRv (124 + 1)) (tgtRv (124 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_125_ok : walkOkB (cRv (125 + 1)) (tgtRv (125 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_126_ok : walkOkB (cRv (126 + 1)) (tgtRv (126 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_127_ok : walkOkB (cRv (127 + 1)) (tgtRv (127 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_128_ok : walkOkB (cRv (128 + 1)) (tgtRv (128 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_129_ok : walkOkB (cRv (129 + 1)) (tgtRv (129 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_130_ok : walkOkB (cRv (130 + 1)) (tgtRv (130 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_131_ok : walkOkB (cRv (131 + 1)) (tgtRv (131 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_132_ok : walkOkB (cRv (132 + 1)) (tgtRv (132 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_133_ok : walkOkB (cRv (133 + 1)) (tgtRv (133 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_134_ok : walkOkB (cRv (134 + 1)) (tgtRv (134 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_135_ok : walkOkB (cRv (135 + 1)) (tgtRv (135 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_136_ok : walkOkB (cRv (136 + 1)) (tgtRv (136 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_137_ok : walkOkB (cRv (137 + 1)) (tgtRv (137 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_138_ok : walkOkB (cRv (138 + 1)) (tgtRv (138 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_139_ok : walkOkB (cRv (139 + 1)) (tgtRv (139 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_140_ok : walkOkB (cRv (140 + 1)) (tgtRv (140 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_141_ok : walkOkB (cRv (141 + 1)) (tgtRv (141 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_142_ok : walkOkB (cRv (142 + 1)) (tgtRv (142 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_143_ok : walkOkB (cRv (143 + 1)) (tgtRv (143 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_144_ok : walkOkB (cRv (144 + 1)) (tgtRv (144 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_145_ok : walkOkB (cRv (145 + 1)) (tgtRv (145 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_146_ok : walkOkB (cRv (146 + 1)) (tgtRv (146 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_147_ok : walkOkB (cRv (147 + 1)) (tgtRv (147 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_148_ok : walkOkB (cRv (148 + 1)) (tgtRv (148 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_149_ok : walkOkB (cRv (149 + 1)) (tgtRv (149 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_150_ok : walkOkB (cRv (150 + 1)) (tgtRv (150 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_151_ok : walkOkB (cRv (151 + 1)) (tgtRv (151 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_152_ok : walkOkB (cRv (152 + 1)) (tgtRv (152 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_153_ok : walkOkB (cRv (153 + 1)) (tgtRv (153 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_154_ok : walkOkB (cRv (154 + 1)) (tgtRv (154 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_155_ok : walkOkB (cRv (155 + 1)) (tgtRv (155 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_156_ok : walkOkB (cRv (156 + 1)) (tgtRv (156 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_157_ok : walkOkB (cRv (157 + 1)) (tgtRv (157 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_158_ok : walkOkB (cRv (158 + 1)) (tgtRv (158 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)

end

end ProverAsm.Layout.X64.Build

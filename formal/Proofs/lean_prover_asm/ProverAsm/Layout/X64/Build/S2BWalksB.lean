module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2), its placements' scan: the scan's heads after the first stacked placement (`cB k`)

Each walk's leaves edges (`leafOkB`).

Each walk's check is its own declaration, by the kernel in the fast form
(`walkOkB_of_F`); the family's check from its members (`all_lt_succ`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wB_0_ok : walkOkB (cB (0 + 1)) (tgtB (0 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_1_ok : walkOkB (cB (1 + 1)) (tgtB (1 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_2_ok : walkOkB (cB (2 + 1)) (tgtB (2 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_3_ok : walkOkB (cB (3 + 1)) (tgtB (3 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_4_ok : walkOkB (cB (4 + 1)) (tgtB (4 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_5_ok : walkOkB (cB (5 + 1)) (tgtB (5 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_6_ok : walkOkB (cB (6 + 1)) (tgtB (6 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_7_ok : walkOkB (cB (7 + 1)) (tgtB (7 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_8_ok : walkOkB (cB (8 + 1)) (tgtB (8 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_9_ok : walkOkB (cB (9 + 1)) (tgtB (9 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_10_ok : walkOkB (cB (10 + 1)) (tgtB (10 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_11_ok : walkOkB (cB (11 + 1)) (tgtB (11 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_12_ok : walkOkB (cB (12 + 1)) (tgtB (12 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_13_ok : walkOkB (cB (13 + 1)) (tgtB (13 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_14_ok : walkOkB (cB (14 + 1)) (tgtB (14 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_15_ok : walkOkB (cB (15 + 1)) (tgtB (15 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_16_ok : walkOkB (cB (16 + 1)) (tgtB (16 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_17_ok : walkOkB (cB (17 + 1)) (tgtB (17 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_18_ok : walkOkB (cB (18 + 1)) (tgtB (18 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_19_ok : walkOkB (cB (19 + 1)) (tgtB (19 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_20_ok : walkOkB (cB (20 + 1)) (tgtB (20 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_21_ok : walkOkB (cB (21 + 1)) (tgtB (21 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_22_ok : walkOkB (cB (22 + 1)) (tgtB (22 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_23_ok : walkOkB (cB (23 + 1)) (tgtB (23 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_24_ok : walkOkB (cB (24 + 1)) (tgtB (24 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_25_ok : walkOkB (cB (25 + 1)) (tgtB (25 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_26_ok : walkOkB (cB (26 + 1)) (tgtB (26 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_27_ok : walkOkB (cB (27 + 1)) (tgtB (27 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_28_ok : walkOkB (cB (28 + 1)) (tgtB (28 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_29_ok : walkOkB (cB (29 + 1)) (tgtB (29 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_30_ok : walkOkB (cB (30 + 1)) (tgtB (30 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_31_ok : walkOkB (cB (31 + 1)) (tgtB (31 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_32_ok : walkOkB (cB (32 + 1)) (tgtB (32 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_33_ok : walkOkB (cB (33 + 1)) (tgtB (33 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_34_ok : walkOkB (cB (34 + 1)) (tgtB (34 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_35_ok : walkOkB (cB (35 + 1)) (tgtB (35 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_36_ok : walkOkB (cB (36 + 1)) (tgtB (36 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_37_ok : walkOkB (cB (37 + 1)) (tgtB (37 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_38_ok : walkOkB (cB (38 + 1)) (tgtB (38 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_39_ok : walkOkB (cB (39 + 1)) (tgtB (39 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_40_ok : walkOkB (cB (40 + 1)) (tgtB (40 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_41_ok : walkOkB (cB (41 + 1)) (tgtB (41 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_42_ok : walkOkB (cB (42 + 1)) (tgtB (42 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_43_ok : walkOkB (cB (43 + 1)) (tgtB (43 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_44_ok : walkOkB (cB (44 + 1)) (tgtB (44 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_45_ok : walkOkB (cB (45 + 1)) (tgtB (45 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_46_ok : walkOkB (cB (46 + 1)) (tgtB (46 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_47_ok : walkOkB (cB (47 + 1)) (tgtB (47 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_48_ok : walkOkB (cB (48 + 1)) (tgtB (48 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_49_ok : walkOkB (cB (49 + 1)) (tgtB (49 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_50_ok : walkOkB (cB (50 + 1)) (tgtB (50 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_51_ok : walkOkB (cB (51 + 1)) (tgtB (51 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_52_ok : walkOkB (cB (52 + 1)) (tgtB (52 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_53_ok : walkOkB (cB (53 + 1)) (tgtB (53 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_54_ok : walkOkB (cB (54 + 1)) (tgtB (54 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_55_ok : walkOkB (cB (55 + 1)) (tgtB (55 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_56_ok : walkOkB (cB (56 + 1)) (tgtB (56 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_57_ok : walkOkB (cB (57 + 1)) (tgtB (57 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_58_ok : walkOkB (cB (58 + 1)) (tgtB (58 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_59_ok : walkOkB (cB (59 + 1)) (tgtB (59 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_60_ok : walkOkB (cB (60 + 1)) (tgtB (60 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_61_ok : walkOkB (cB (61 + 1)) (tgtB (61 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_62_ok : walkOkB (cB (62 + 1)) (tgtB (62 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_63_ok : walkOkB (cB (63 + 1)) (tgtB (63 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_64_ok : walkOkB (cB (64 + 1)) (tgtB (64 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_65_ok : walkOkB (cB (65 + 1)) (tgtB (65 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_66_ok : walkOkB (cB (66 + 1)) (tgtB (66 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_67_ok : walkOkB (cB (67 + 1)) (tgtB (67 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_68_ok : walkOkB (cB (68 + 1)) (tgtB (68 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_69_ok : walkOkB (cB (69 + 1)) (tgtB (69 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_70_ok : walkOkB (cB (70 + 1)) (tgtB (70 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_71_ok : walkOkB (cB (71 + 1)) (tgtB (71 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_72_ok : walkOkB (cB (72 + 1)) (tgtB (72 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_73_ok : walkOkB (cB (73 + 1)) (tgtB (73 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_74_ok : walkOkB (cB (74 + 1)) (tgtB (74 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_75_ok : walkOkB (cB (75 + 1)) (tgtB (75 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_76_ok : walkOkB (cB (76 + 1)) (tgtB (76 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_77_ok : walkOkB (cB (77 + 1)) (tgtB (77 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_78_ok : walkOkB (cB (78 + 1)) (tgtB (78 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_79_ok : walkOkB (cB (79 + 1)) (tgtB (79 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_80_ok : walkOkB (cB (80 + 1)) (tgtB (80 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_81_ok : walkOkB (cB (81 + 1)) (tgtB (81 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_82_ok : walkOkB (cB (82 + 1)) (tgtB (82 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_83_ok : walkOkB (cB (83 + 1)) (tgtB (83 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_84_ok : walkOkB (cB (84 + 1)) (tgtB (84 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_85_ok : walkOkB (cB (85 + 1)) (tgtB (85 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_86_ok : walkOkB (cB (86 + 1)) (tgtB (86 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_87_ok : walkOkB (cB (87 + 1)) (tgtB (87 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_88_ok : walkOkB (cB (88 + 1)) (tgtB (88 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_89_ok : walkOkB (cB (89 + 1)) (tgtB (89 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_90_ok : walkOkB (cB (90 + 1)) (tgtB (90 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_91_ok : walkOkB (cB (91 + 1)) (tgtB (91 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_92_ok : walkOkB (cB (92 + 1)) (tgtB (92 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_93_ok : walkOkB (cB (93 + 1)) (tgtB (93 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_94_ok : walkOkB (cB (94 + 1)) (tgtB (94 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_95_ok : walkOkB (cB (95 + 1)) (tgtB (95 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_96_ok : walkOkB (cB (96 + 1)) (tgtB (96 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_97_ok : walkOkB (cB (97 + 1)) (tgtB (97 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_98_ok : walkOkB (cB (98 + 1)) (tgtB (98 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_99_ok : walkOkB (cB (99 + 1)) (tgtB (99 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_100_ok : walkOkB (cB (100 + 1)) (tgtB (100 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_101_ok : walkOkB (cB (101 + 1)) (tgtB (101 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_102_ok : walkOkB (cB (102 + 1)) (tgtB (102 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_103_ok : walkOkB (cB (103 + 1)) (tgtB (103 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_104_ok : walkOkB (cB (104 + 1)) (tgtB (104 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_105_ok : walkOkB (cB (105 + 1)) (tgtB (105 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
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
theorem wB_159_ok : walkOkB (cB (159 + 1)) (tgtB (159 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_160_ok : walkOkB (cB (160 + 1)) (tgtB (160 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_161_ok : walkOkB (cB (161 + 1)) (tgtB (161 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_162_ok : walkOkB (cB (162 + 1)) (tgtB (162 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_163_ok : walkOkB (cB (163 + 1)) (tgtB (163 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_164_ok : walkOkB (cB (164 + 1)) (tgtB (164 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_165_ok : walkOkB (cB (165 + 1)) (tgtB (165 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_166_ok : walkOkB (cB (166 + 1)) (tgtB (166 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_167_ok : walkOkB (cB (167 + 1)) (tgtB (167 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_168_ok : walkOkB (cB (168 + 1)) (tgtB (168 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_169_ok : walkOkB (cB (169 + 1)) (tgtB (169 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_170_ok : walkOkB (cB (170 + 1)) (tgtB (170 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_171_ok : walkOkB (cB (171 + 1)) (tgtB (171 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_172_ok : walkOkB (cB (172 + 1)) (tgtB (172 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_173_ok : walkOkB (cB (173 + 1)) (tgtB (173 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_174_ok : walkOkB (cB (174 + 1)) (tgtB (174 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_175_ok : walkOkB (cB (175 + 1)) (tgtB (175 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_176_ok : walkOkB (cB (176 + 1)) (tgtB (176 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_177_ok : walkOkB (cB (177 + 1)) (tgtB (177 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_178_ok : walkOkB (cB (178 + 1)) (tgtB (178 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_179_ok : walkOkB (cB (179 + 1)) (tgtB (179 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_180_ok : walkOkB (cB (180 + 1)) (tgtB (180 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_181_ok : walkOkB (cB (181 + 1)) (tgtB (181 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_182_ok : walkOkB (cB (182 + 1)) (tgtB (182 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_183_ok : walkOkB (cB (183 + 1)) (tgtB (183 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_184_ok : walkOkB (cB (184 + 1)) (tgtB (184 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_185_ok : walkOkB (cB (185 + 1)) (tgtB (185 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_186_ok : walkOkB (cB (186 + 1)) (tgtB (186 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_187_ok : walkOkB (cB (187 + 1)) (tgtB (187 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_188_ok : walkOkB (cB (188 + 1)) (tgtB (188 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_189_ok : walkOkB (cB (189 + 1)) (tgtB (189 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_190_ok : walkOkB (cB (190 + 1)) (tgtB (190 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_191_ok : walkOkB (cB (191 + 1)) (tgtB (191 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_192_ok : walkOkB (cB (192 + 1)) (tgtB (192 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_193_ok : walkOkB (cB (193 + 1)) (tgtB (193 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_194_ok : walkOkB (cB (194 + 1)) (tgtB (194 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_195_ok : walkOkB (cB (195 + 1)) (tgtB (195 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_196_ok : walkOkB (cB (196 + 1)) (tgtB (196 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_197_ok : walkOkB (cB (197 + 1)) (tgtB (197 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_198_ok : walkOkB (cB (198 + 1)) (tgtB (198 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_199_ok : walkOkB (cB (199 + 1)) (tgtB (199 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_200_ok : walkOkB (cB (200 + 1)) (tgtB (200 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_201_ok : walkOkB (cB (201 + 1)) (tgtB (201 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_202_ok : walkOkB (cB (202 + 1)) (tgtB (202 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_203_ok : walkOkB (cB (203 + 1)) (tgtB (203 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_204_ok : walkOkB (cB (204 + 1)) (tgtB (204 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_205_ok : walkOkB (cB (205 + 1)) (tgtB (205 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_206_ok : walkOkB (cB (206 + 1)) (tgtB (206 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_207_ok : walkOkB (cB (207 + 1)) (tgtB (207 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_208_ok : walkOkB (cB (208 + 1)) (tgtB (208 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_209_ok : walkOkB (cB (209 + 1)) (tgtB (209 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)

theorem wB_ok : ∀ k : Fin 210, walkOkB (cB (k + 1)) (tgtB (k + 1)) = true := by
  have h : ∀ k < 210, walkOkB (cB (k + 1)) (tgtB (k + 1)) = true := by
    refine all_lt_succ ?_ wB_209_ok
    refine all_lt_succ ?_ wB_208_ok
    refine all_lt_succ ?_ wB_207_ok
    refine all_lt_succ ?_ wB_206_ok
    refine all_lt_succ ?_ wB_205_ok
    refine all_lt_succ ?_ wB_204_ok
    refine all_lt_succ ?_ wB_203_ok
    refine all_lt_succ ?_ wB_202_ok
    refine all_lt_succ ?_ wB_201_ok
    refine all_lt_succ ?_ wB_200_ok
    refine all_lt_succ ?_ wB_199_ok
    refine all_lt_succ ?_ wB_198_ok
    refine all_lt_succ ?_ wB_197_ok
    refine all_lt_succ ?_ wB_196_ok
    refine all_lt_succ ?_ wB_195_ok
    refine all_lt_succ ?_ wB_194_ok
    refine all_lt_succ ?_ wB_193_ok
    refine all_lt_succ ?_ wB_192_ok
    refine all_lt_succ ?_ wB_191_ok
    refine all_lt_succ ?_ wB_190_ok
    refine all_lt_succ ?_ wB_189_ok
    refine all_lt_succ ?_ wB_188_ok
    refine all_lt_succ ?_ wB_187_ok
    refine all_lt_succ ?_ wB_186_ok
    refine all_lt_succ ?_ wB_185_ok
    refine all_lt_succ ?_ wB_184_ok
    refine all_lt_succ ?_ wB_183_ok
    refine all_lt_succ ?_ wB_182_ok
    refine all_lt_succ ?_ wB_181_ok
    refine all_lt_succ ?_ wB_180_ok
    refine all_lt_succ ?_ wB_179_ok
    refine all_lt_succ ?_ wB_178_ok
    refine all_lt_succ ?_ wB_177_ok
    refine all_lt_succ ?_ wB_176_ok
    refine all_lt_succ ?_ wB_175_ok
    refine all_lt_succ ?_ wB_174_ok
    refine all_lt_succ ?_ wB_173_ok
    refine all_lt_succ ?_ wB_172_ok
    refine all_lt_succ ?_ wB_171_ok
    refine all_lt_succ ?_ wB_170_ok
    refine all_lt_succ ?_ wB_169_ok
    refine all_lt_succ ?_ wB_168_ok
    refine all_lt_succ ?_ wB_167_ok
    refine all_lt_succ ?_ wB_166_ok
    refine all_lt_succ ?_ wB_165_ok
    refine all_lt_succ ?_ wB_164_ok
    refine all_lt_succ ?_ wB_163_ok
    refine all_lt_succ ?_ wB_162_ok
    refine all_lt_succ ?_ wB_161_ok
    refine all_lt_succ ?_ wB_160_ok
    refine all_lt_succ ?_ wB_159_ok
    refine all_lt_succ ?_ wB_158_ok
    refine all_lt_succ ?_ wB_157_ok
    refine all_lt_succ ?_ wB_156_ok
    refine all_lt_succ ?_ wB_155_ok
    refine all_lt_succ ?_ wB_154_ok
    refine all_lt_succ ?_ wB_153_ok
    refine all_lt_succ ?_ wB_152_ok
    refine all_lt_succ ?_ wB_151_ok
    refine all_lt_succ ?_ wB_150_ok
    refine all_lt_succ ?_ wB_149_ok
    refine all_lt_succ ?_ wB_148_ok
    refine all_lt_succ ?_ wB_147_ok
    refine all_lt_succ ?_ wB_146_ok
    refine all_lt_succ ?_ wB_145_ok
    refine all_lt_succ ?_ wB_144_ok
    refine all_lt_succ ?_ wB_143_ok
    refine all_lt_succ ?_ wB_142_ok
    refine all_lt_succ ?_ wB_141_ok
    refine all_lt_succ ?_ wB_140_ok
    refine all_lt_succ ?_ wB_139_ok
    refine all_lt_succ ?_ wB_138_ok
    refine all_lt_succ ?_ wB_137_ok
    refine all_lt_succ ?_ wB_136_ok
    refine all_lt_succ ?_ wB_135_ok
    refine all_lt_succ ?_ wB_134_ok
    refine all_lt_succ ?_ wB_133_ok
    refine all_lt_succ ?_ wB_132_ok
    refine all_lt_succ ?_ wB_131_ok
    refine all_lt_succ ?_ wB_130_ok
    refine all_lt_succ ?_ wB_129_ok
    refine all_lt_succ ?_ wB_128_ok
    refine all_lt_succ ?_ wB_127_ok
    refine all_lt_succ ?_ wB_126_ok
    refine all_lt_succ ?_ wB_125_ok
    refine all_lt_succ ?_ wB_124_ok
    refine all_lt_succ ?_ wB_123_ok
    refine all_lt_succ ?_ wB_122_ok
    refine all_lt_succ ?_ wB_121_ok
    refine all_lt_succ ?_ wB_120_ok
    refine all_lt_succ ?_ wB_119_ok
    refine all_lt_succ ?_ wB_118_ok
    refine all_lt_succ ?_ wB_117_ok
    refine all_lt_succ ?_ wB_116_ok
    refine all_lt_succ ?_ wB_115_ok
    refine all_lt_succ ?_ wB_114_ok
    refine all_lt_succ ?_ wB_113_ok
    refine all_lt_succ ?_ wB_112_ok
    refine all_lt_succ ?_ wB_111_ok
    refine all_lt_succ ?_ wB_110_ok
    refine all_lt_succ ?_ wB_109_ok
    refine all_lt_succ ?_ wB_108_ok
    refine all_lt_succ ?_ wB_107_ok
    refine all_lt_succ ?_ wB_106_ok
    refine all_lt_succ ?_ wB_105_ok
    refine all_lt_succ ?_ wB_104_ok
    refine all_lt_succ ?_ wB_103_ok
    refine all_lt_succ ?_ wB_102_ok
    refine all_lt_succ ?_ wB_101_ok
    refine all_lt_succ ?_ wB_100_ok
    refine all_lt_succ ?_ wB_99_ok
    refine all_lt_succ ?_ wB_98_ok
    refine all_lt_succ ?_ wB_97_ok
    refine all_lt_succ ?_ wB_96_ok
    refine all_lt_succ ?_ wB_95_ok
    refine all_lt_succ ?_ wB_94_ok
    refine all_lt_succ ?_ wB_93_ok
    refine all_lt_succ ?_ wB_92_ok
    refine all_lt_succ ?_ wB_91_ok
    refine all_lt_succ ?_ wB_90_ok
    refine all_lt_succ ?_ wB_89_ok
    refine all_lt_succ ?_ wB_88_ok
    refine all_lt_succ ?_ wB_87_ok
    refine all_lt_succ ?_ wB_86_ok
    refine all_lt_succ ?_ wB_85_ok
    refine all_lt_succ ?_ wB_84_ok
    refine all_lt_succ ?_ wB_83_ok
    refine all_lt_succ ?_ wB_82_ok
    refine all_lt_succ ?_ wB_81_ok
    refine all_lt_succ ?_ wB_80_ok
    refine all_lt_succ ?_ wB_79_ok
    refine all_lt_succ ?_ wB_78_ok
    refine all_lt_succ ?_ wB_77_ok
    refine all_lt_succ ?_ wB_76_ok
    refine all_lt_succ ?_ wB_75_ok
    refine all_lt_succ ?_ wB_74_ok
    refine all_lt_succ ?_ wB_73_ok
    refine all_lt_succ ?_ wB_72_ok
    refine all_lt_succ ?_ wB_71_ok
    refine all_lt_succ ?_ wB_70_ok
    refine all_lt_succ ?_ wB_69_ok
    refine all_lt_succ ?_ wB_68_ok
    refine all_lt_succ ?_ wB_67_ok
    refine all_lt_succ ?_ wB_66_ok
    refine all_lt_succ ?_ wB_65_ok
    refine all_lt_succ ?_ wB_64_ok
    refine all_lt_succ ?_ wB_63_ok
    refine all_lt_succ ?_ wB_62_ok
    refine all_lt_succ ?_ wB_61_ok
    refine all_lt_succ ?_ wB_60_ok
    refine all_lt_succ ?_ wB_59_ok
    refine all_lt_succ ?_ wB_58_ok
    refine all_lt_succ ?_ wB_57_ok
    refine all_lt_succ ?_ wB_56_ok
    refine all_lt_succ ?_ wB_55_ok
    refine all_lt_succ ?_ wB_54_ok
    refine all_lt_succ ?_ wB_53_ok
    refine all_lt_succ ?_ wB_52_ok
    refine all_lt_succ ?_ wB_51_ok
    refine all_lt_succ ?_ wB_50_ok
    refine all_lt_succ ?_ wB_49_ok
    refine all_lt_succ ?_ wB_48_ok
    refine all_lt_succ ?_ wB_47_ok
    refine all_lt_succ ?_ wB_46_ok
    refine all_lt_succ ?_ wB_45_ok
    refine all_lt_succ ?_ wB_44_ok
    refine all_lt_succ ?_ wB_43_ok
    refine all_lt_succ ?_ wB_42_ok
    refine all_lt_succ ?_ wB_41_ok
    refine all_lt_succ ?_ wB_40_ok
    refine all_lt_succ ?_ wB_39_ok
    refine all_lt_succ ?_ wB_38_ok
    refine all_lt_succ ?_ wB_37_ok
    refine all_lt_succ ?_ wB_36_ok
    refine all_lt_succ ?_ wB_35_ok
    refine all_lt_succ ?_ wB_34_ok
    refine all_lt_succ ?_ wB_33_ok
    refine all_lt_succ ?_ wB_32_ok
    refine all_lt_succ ?_ wB_31_ok
    refine all_lt_succ ?_ wB_30_ok
    refine all_lt_succ ?_ wB_29_ok
    refine all_lt_succ ?_ wB_28_ok
    refine all_lt_succ ?_ wB_27_ok
    refine all_lt_succ ?_ wB_26_ok
    refine all_lt_succ ?_ wB_25_ok
    refine all_lt_succ ?_ wB_24_ok
    refine all_lt_succ ?_ wB_23_ok
    refine all_lt_succ ?_ wB_22_ok
    refine all_lt_succ ?_ wB_21_ok
    refine all_lt_succ ?_ wB_20_ok
    refine all_lt_succ ?_ wB_19_ok
    refine all_lt_succ ?_ wB_18_ok
    refine all_lt_succ ?_ wB_17_ok
    refine all_lt_succ ?_ wB_16_ok
    refine all_lt_succ ?_ wB_15_ok
    refine all_lt_succ ?_ wB_14_ok
    refine all_lt_succ ?_ wB_13_ok
    refine all_lt_succ ?_ wB_12_ok
    refine all_lt_succ ?_ wB_11_ok
    refine all_lt_succ ?_ wB_10_ok
    refine all_lt_succ ?_ wB_9_ok
    refine all_lt_succ ?_ wB_8_ok
    refine all_lt_succ ?_ wB_7_ok
    refine all_lt_succ ?_ wB_6_ok
    refine all_lt_succ ?_ wB_5_ok
    refine all_lt_succ ?_ wB_4_ok
    refine all_lt_succ ?_ wB_3_ok
    refine all_lt_succ ?_ wB_2_ok
    refine all_lt_succ ?_ wB_1_ok
    refine all_lt_succ ?_ wB_0_ok
    exact all_lt_zero
  exact fun k => h k k.2

end

end ProverAsm.Layout.X64.Build

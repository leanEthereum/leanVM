module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the scan's heads after the first stacked placement (`cB k`)

The family's members 53 to 105; its check from its members (`all_lt_succ`) is `S2BWalksB`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fB` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wB_53_ok : walkOkBG (cB (53 + 1)) (tgtB (53 + 1)) (fB (53 + 1)) = true := by
  decide +kernel
theorem wB_54_ok : walkOkBG (cB (54 + 1)) (tgtB (54 + 1)) (fB (54 + 1)) = true := by
  decide +kernel
theorem wB_55_ok : walkOkBG (cB (55 + 1)) (tgtB (55 + 1)) (fB (55 + 1)) = true := by
  decide +kernel
theorem wB_56_ok : walkOkBG (cB (56 + 1)) (tgtB (56 + 1)) (fB (56 + 1)) = true := by
  decide +kernel
theorem wB_57_ok : walkOkBG (cB (57 + 1)) (tgtB (57 + 1)) (fB (57 + 1)) = true := by
  decide +kernel
theorem wB_58_ok : walkOkBG (cB (58 + 1)) (tgtB (58 + 1)) (fB (58 + 1)) = true := by
  decide +kernel
theorem wB_59_ok : walkOkBG (cB (59 + 1)) (tgtB (59 + 1)) (fB (59 + 1)) = true := by
  decide +kernel
theorem wB_60_ok : walkOkBG (cB (60 + 1)) (tgtB (60 + 1)) (fB (60 + 1)) = true := by
  decide +kernel
theorem wB_61_ok : walkOkBG (cB (61 + 1)) (tgtB (61 + 1)) (fB (61 + 1)) = true := by
  decide +kernel
theorem wB_62_ok : walkOkBG (cB (62 + 1)) (tgtB (62 + 1)) (fB (62 + 1)) = true := by
  decide +kernel
theorem wB_63_ok : walkOkBG (cB (63 + 1)) (tgtB (63 + 1)) (fB (63 + 1)) = true := by
  decide +kernel
theorem wB_64_ok : walkOkBG (cB (64 + 1)) (tgtB (64 + 1)) (fB (64 + 1)) = true := by
  decide +kernel
theorem wB_65_ok : walkOkBG (cB (65 + 1)) (tgtB (65 + 1)) (fB (65 + 1)) = true := by
  decide +kernel
theorem wB_66_ok : walkOkBG (cB (66 + 1)) (tgtB (66 + 1)) (fB (66 + 1)) = true := by
  decide +kernel
theorem wB_67_ok : walkOkBG (cB (67 + 1)) (tgtB (67 + 1)) (fB (67 + 1)) = true := by
  decide +kernel
theorem wB_68_ok : walkOkBG (cB (68 + 1)) (tgtB (68 + 1)) (fB (68 + 1)) = true := by
  decide +kernel
theorem wB_69_ok : walkOkBG (cB (69 + 1)) (tgtB (69 + 1)) (fB (69 + 1)) = true := by
  decide +kernel
theorem wB_70_ok : walkOkBG (cB (70 + 1)) (tgtB (70 + 1)) (fB (70 + 1)) = true := by
  decide +kernel
theorem wB_71_ok : walkOkBG (cB (71 + 1)) (tgtB (71 + 1)) (fB (71 + 1)) = true := by
  decide +kernel
theorem wB_72_ok : walkOkBG (cB (72 + 1)) (tgtB (72 + 1)) (fB (72 + 1)) = true := by
  decide +kernel
theorem wB_73_ok : walkOkBG (cB (73 + 1)) (tgtB (73 + 1)) (fB (73 + 1)) = true := by
  decide +kernel
theorem wB_74_ok : walkOkBG (cB (74 + 1)) (tgtB (74 + 1)) (fB (74 + 1)) = true := by
  decide +kernel
theorem wB_75_ok : walkOkBG (cB (75 + 1)) (tgtB (75 + 1)) (fB (75 + 1)) = true := by
  decide +kernel
theorem wB_76_ok : walkOkBG (cB (76 + 1)) (tgtB (76 + 1)) (fB (76 + 1)) = true := by
  decide +kernel
theorem wB_77_ok : walkOkBG (cB (77 + 1)) (tgtB (77 + 1)) (fB (77 + 1)) = true := by
  decide +kernel
theorem wB_78_ok : walkOkBG (cB (78 + 1)) (tgtB (78 + 1)) (fB (78 + 1)) = true := by
  decide +kernel
theorem wB_79_ok : walkOkBG (cB (79 + 1)) (tgtB (79 + 1)) (fB (79 + 1)) = true := by
  decide +kernel
theorem wB_80_ok : walkOkBG (cB (80 + 1)) (tgtB (80 + 1)) (fB (80 + 1)) = true := by
  decide +kernel
theorem wB_81_ok : walkOkBG (cB (81 + 1)) (tgtB (81 + 1)) (fB (81 + 1)) = true := by
  decide +kernel
theorem wB_82_ok : walkOkBG (cB (82 + 1)) (tgtB (82 + 1)) (fB (82 + 1)) = true := by
  decide +kernel
theorem wB_83_ok : walkOkBG (cB (83 + 1)) (tgtB (83 + 1)) (fB (83 + 1)) = true := by
  decide +kernel
theorem wB_84_ok : walkOkBG (cB (84 + 1)) (tgtB (84 + 1)) (fB (84 + 1)) = true := by
  decide +kernel
theorem wB_85_ok : walkOkBG (cB (85 + 1)) (tgtB (85 + 1)) (fB (85 + 1)) = true := by
  decide +kernel
theorem wB_86_ok : walkOkBG (cB (86 + 1)) (tgtB (86 + 1)) (fB (86 + 1)) = true := by
  decide +kernel
theorem wB_87_ok : walkOkBG (cB (87 + 1)) (tgtB (87 + 1)) (fB (87 + 1)) = true := by
  decide +kernel
theorem wB_88_ok : walkOkBG (cB (88 + 1)) (tgtB (88 + 1)) (fB (88 + 1)) = true := by
  decide +kernel
theorem wB_89_ok : walkOkBG (cB (89 + 1)) (tgtB (89 + 1)) (fB (89 + 1)) = true := by
  decide +kernel
theorem wB_90_ok : walkOkBG (cB (90 + 1)) (tgtB (90 + 1)) (fB (90 + 1)) = true := by
  decide +kernel
theorem wB_91_ok : walkOkBG (cB (91 + 1)) (tgtB (91 + 1)) (fB (91 + 1)) = true := by
  decide +kernel
theorem wB_92_ok : walkOkBG (cB (92 + 1)) (tgtB (92 + 1)) (fB (92 + 1)) = true := by
  decide +kernel
theorem wB_93_ok : walkOkBG (cB (93 + 1)) (tgtB (93 + 1)) (fB (93 + 1)) = true := by
  decide +kernel
theorem wB_94_ok : walkOkBG (cB (94 + 1)) (tgtB (94 + 1)) (fB (94 + 1)) = true := by
  decide +kernel
theorem wB_95_ok : walkOkBG (cB (95 + 1)) (tgtB (95 + 1)) (fB (95 + 1)) = true := by
  decide +kernel
theorem wB_96_ok : walkOkBG (cB (96 + 1)) (tgtB (96 + 1)) (fB (96 + 1)) = true := by
  decide +kernel
theorem wB_97_ok : walkOkBG (cB (97 + 1)) (tgtB (97 + 1)) (fB (97 + 1)) = true := by
  decide +kernel
theorem wB_98_ok : walkOkBG (cB (98 + 1)) (tgtB (98 + 1)) (fB (98 + 1)) = true := by
  decide +kernel
theorem wB_99_ok : walkOkBG (cB (99 + 1)) (tgtB (99 + 1)) (fB (99 + 1)) = true := by
  decide +kernel
theorem wB_100_ok : walkOkBG (cB (100 + 1)) (tgtB (100 + 1)) (fB (100 + 1)) = true := by
  decide +kernel
theorem wB_101_ok : walkOkBG (cB (101 + 1)) (tgtB (101 + 1)) (fB (101 + 1)) = true := by
  decide +kernel
theorem wB_102_ok : walkOkBG (cB (102 + 1)) (tgtB (102 + 1)) (fB (102 + 1)) = true := by
  decide +kernel
theorem wB_103_ok : walkOkBG (cB (103 + 1)) (tgtB (103 + 1)) (fB (103 + 1)) = true := by
  decide +kernel
theorem wB_104_ok : walkOkBG (cB (104 + 1)) (tgtB (104 + 1)) (fB (104 + 1)) = true := by
  decide +kernel
theorem wB_105_ok : walkOkBG (cB (105 + 1)) (tgtB (105 + 1)) (fB (105 + 1)) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build

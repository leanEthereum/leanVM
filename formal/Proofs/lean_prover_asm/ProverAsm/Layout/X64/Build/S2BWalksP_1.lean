module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the pushes (`cP k`)

The family's members 53 to 105; its check from its members (`all_lt_succ`) is `S2BWalksP`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fP` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wP_53_ok : walkOkBG (cP (53 + 1)) (tgtP (53 + 1)) (fP (53 + 1)) = true := by
  decide +kernel
theorem wP_54_ok : walkOkBG (cP (54 + 1)) (tgtP (54 + 1)) (fP (54 + 1)) = true := by
  decide +kernel
theorem wP_55_ok : walkOkBG (cP (55 + 1)) (tgtP (55 + 1)) (fP (55 + 1)) = true := by
  decide +kernel
theorem wP_56_ok : walkOkBG (cP (56 + 1)) (tgtP (56 + 1)) (fP (56 + 1)) = true := by
  decide +kernel
theorem wP_57_ok : walkOkBG (cP (57 + 1)) (tgtP (57 + 1)) (fP (57 + 1)) = true := by
  decide +kernel
theorem wP_58_ok : walkOkBG (cP (58 + 1)) (tgtP (58 + 1)) (fP (58 + 1)) = true := by
  decide +kernel
theorem wP_59_ok : walkOkBG (cP (59 + 1)) (tgtP (59 + 1)) (fP (59 + 1)) = true := by
  decide +kernel
theorem wP_60_ok : walkOkBG (cP (60 + 1)) (tgtP (60 + 1)) (fP (60 + 1)) = true := by
  decide +kernel
theorem wP_61_ok : walkOkBG (cP (61 + 1)) (tgtP (61 + 1)) (fP (61 + 1)) = true := by
  decide +kernel
theorem wP_62_ok : walkOkBG (cP (62 + 1)) (tgtP (62 + 1)) (fP (62 + 1)) = true := by
  decide +kernel
theorem wP_63_ok : walkOkBG (cP (63 + 1)) (tgtP (63 + 1)) (fP (63 + 1)) = true := by
  decide +kernel
theorem wP_64_ok : walkOkBG (cP (64 + 1)) (tgtP (64 + 1)) (fP (64 + 1)) = true := by
  decide +kernel
theorem wP_65_ok : walkOkBG (cP (65 + 1)) (tgtP (65 + 1)) (fP (65 + 1)) = true := by
  decide +kernel
theorem wP_66_ok : walkOkBG (cP (66 + 1)) (tgtP (66 + 1)) (fP (66 + 1)) = true := by
  decide +kernel
theorem wP_67_ok : walkOkBG (cP (67 + 1)) (tgtP (67 + 1)) (fP (67 + 1)) = true := by
  decide +kernel
theorem wP_68_ok : walkOkBG (cP (68 + 1)) (tgtP (68 + 1)) (fP (68 + 1)) = true := by
  decide +kernel
theorem wP_69_ok : walkOkBG (cP (69 + 1)) (tgtP (69 + 1)) (fP (69 + 1)) = true := by
  decide +kernel
theorem wP_70_ok : walkOkBG (cP (70 + 1)) (tgtP (70 + 1)) (fP (70 + 1)) = true := by
  decide +kernel
theorem wP_71_ok : walkOkBG (cP (71 + 1)) (tgtP (71 + 1)) (fP (71 + 1)) = true := by
  decide +kernel
theorem wP_72_ok : walkOkBG (cP (72 + 1)) (tgtP (72 + 1)) (fP (72 + 1)) = true := by
  decide +kernel
theorem wP_73_ok : walkOkBG (cP (73 + 1)) (tgtP (73 + 1)) (fP (73 + 1)) = true := by
  decide +kernel
theorem wP_74_ok : walkOkBG (cP (74 + 1)) (tgtP (74 + 1)) (fP (74 + 1)) = true := by
  decide +kernel
theorem wP_75_ok : walkOkBG (cP (75 + 1)) (tgtP (75 + 1)) (fP (75 + 1)) = true := by
  decide +kernel
theorem wP_76_ok : walkOkBG (cP (76 + 1)) (tgtP (76 + 1)) (fP (76 + 1)) = true := by
  decide +kernel
theorem wP_77_ok : walkOkBG (cP (77 + 1)) (tgtP (77 + 1)) (fP (77 + 1)) = true := by
  decide +kernel
theorem wP_78_ok : walkOkBG (cP (78 + 1)) (tgtP (78 + 1)) (fP (78 + 1)) = true := by
  decide +kernel
theorem wP_79_ok : walkOkBG (cP (79 + 1)) (tgtP (79 + 1)) (fP (79 + 1)) = true := by
  decide +kernel
theorem wP_80_ok : walkOkBG (cP (80 + 1)) (tgtP (80 + 1)) (fP (80 + 1)) = true := by
  decide +kernel
theorem wP_81_ok : walkOkBG (cP (81 + 1)) (tgtP (81 + 1)) (fP (81 + 1)) = true := by
  decide +kernel
theorem wP_82_ok : walkOkBG (cP (82 + 1)) (tgtP (82 + 1)) (fP (82 + 1)) = true := by
  decide +kernel
theorem wP_83_ok : walkOkBG (cP (83 + 1)) (tgtP (83 + 1)) (fP (83 + 1)) = true := by
  decide +kernel
theorem wP_84_ok : walkOkBG (cP (84 + 1)) (tgtP (84 + 1)) (fP (84 + 1)) = true := by
  decide +kernel
theorem wP_85_ok : walkOkBG (cP (85 + 1)) (tgtP (85 + 1)) (fP (85 + 1)) = true := by
  decide +kernel
theorem wP_86_ok : walkOkBG (cP (86 + 1)) (tgtP (86 + 1)) (fP (86 + 1)) = true := by
  decide +kernel
theorem wP_87_ok : walkOkBG (cP (87 + 1)) (tgtP (87 + 1)) (fP (87 + 1)) = true := by
  decide +kernel
theorem wP_88_ok : walkOkBG (cP (88 + 1)) (tgtP (88 + 1)) (fP (88 + 1)) = true := by
  decide +kernel
theorem wP_89_ok : walkOkBG (cP (89 + 1)) (tgtP (89 + 1)) (fP (89 + 1)) = true := by
  decide +kernel
theorem wP_90_ok : walkOkBG (cP (90 + 1)) (tgtP (90 + 1)) (fP (90 + 1)) = true := by
  decide +kernel
theorem wP_91_ok : walkOkBG (cP (91 + 1)) (tgtP (91 + 1)) (fP (91 + 1)) = true := by
  decide +kernel
theorem wP_92_ok : walkOkBG (cP (92 + 1)) (tgtP (92 + 1)) (fP (92 + 1)) = true := by
  decide +kernel
theorem wP_93_ok : walkOkBG (cP (93 + 1)) (tgtP (93 + 1)) (fP (93 + 1)) = true := by
  decide +kernel
theorem wP_94_ok : walkOkBG (cP (94 + 1)) (tgtP (94 + 1)) (fP (94 + 1)) = true := by
  decide +kernel
theorem wP_95_ok : walkOkBG (cP (95 + 1)) (tgtP (95 + 1)) (fP (95 + 1)) = true := by
  decide +kernel
theorem wP_96_ok : walkOkBG (cP (96 + 1)) (tgtP (96 + 1)) (fP (96 + 1)) = true := by
  decide +kernel
theorem wP_97_ok : walkOkBG (cP (97 + 1)) (tgtP (97 + 1)) (fP (97 + 1)) = true := by
  decide +kernel
theorem wP_98_ok : walkOkBG (cP (98 + 1)) (tgtP (98 + 1)) (fP (98 + 1)) = true := by
  decide +kernel
theorem wP_99_ok : walkOkBG (cP (99 + 1)) (tgtP (99 + 1)) (fP (99 + 1)) = true := by
  decide +kernel
theorem wP_100_ok : walkOkBG (cP (100 + 1)) (tgtP (100 + 1)) (fP (100 + 1)) = true := by
  decide +kernel
theorem wP_101_ok : walkOkBG (cP (101 + 1)) (tgtP (101 + 1)) (fP (101 + 1)) = true := by
  decide +kernel
theorem wP_102_ok : walkOkBG (cP (102 + 1)) (tgtP (102 + 1)) (fP (102 + 1)) = true := by
  decide +kernel
theorem wP_103_ok : walkOkBG (cP (103 + 1)) (tgtP (103 + 1)) (fP (103 + 1)) = true := by
  decide +kernel
theorem wP_104_ok : walkOkBG (cP (104 + 1)) (tgtP (104 + 1)) (fP (104 + 1)) = true := by
  decide +kernel
theorem wP_105_ok : walkOkBG (cP (105 + 1)) (tgtP (105 + 1)) (fP (105 + 1)) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build

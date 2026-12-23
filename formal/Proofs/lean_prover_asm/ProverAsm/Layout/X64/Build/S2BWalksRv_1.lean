module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the growths' returns (`cRv k`)

The family's members 53 to 105; its check from its members (`all_lt_succ`) is `S2BWalksRv`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fRv` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wRv_53_ok : walkOkBG (cRv (53 + 1)) (tgtRv (53 + 1)) (fRv (53 + 1)) = true := by
  decide +kernel
theorem wRv_54_ok : walkOkBG (cRv (54 + 1)) (tgtRv (54 + 1)) (fRv (54 + 1)) = true := by
  decide +kernel
theorem wRv_55_ok : walkOkBG (cRv (55 + 1)) (tgtRv (55 + 1)) (fRv (55 + 1)) = true := by
  decide +kernel
theorem wRv_56_ok : walkOkBG (cRv (56 + 1)) (tgtRv (56 + 1)) (fRv (56 + 1)) = true := by
  decide +kernel
theorem wRv_57_ok : walkOkBG (cRv (57 + 1)) (tgtRv (57 + 1)) (fRv (57 + 1)) = true := by
  decide +kernel
theorem wRv_58_ok : walkOkBG (cRv (58 + 1)) (tgtRv (58 + 1)) (fRv (58 + 1)) = true := by
  decide +kernel
theorem wRv_59_ok : walkOkBG (cRv (59 + 1)) (tgtRv (59 + 1)) (fRv (59 + 1)) = true := by
  decide +kernel
theorem wRv_60_ok : walkOkBG (cRv (60 + 1)) (tgtRv (60 + 1)) (fRv (60 + 1)) = true := by
  decide +kernel
theorem wRv_61_ok : walkOkBG (cRv (61 + 1)) (tgtRv (61 + 1)) (fRv (61 + 1)) = true := by
  decide +kernel
theorem wRv_62_ok : walkOkBG (cRv (62 + 1)) (tgtRv (62 + 1)) (fRv (62 + 1)) = true := by
  decide +kernel
theorem wRv_63_ok : walkOkBG (cRv (63 + 1)) (tgtRv (63 + 1)) (fRv (63 + 1)) = true := by
  decide +kernel
theorem wRv_64_ok : walkOkBG (cRv (64 + 1)) (tgtRv (64 + 1)) (fRv (64 + 1)) = true := by
  decide +kernel
theorem wRv_65_ok : walkOkBG (cRv (65 + 1)) (tgtRv (65 + 1)) (fRv (65 + 1)) = true := by
  decide +kernel
theorem wRv_66_ok : walkOkBG (cRv (66 + 1)) (tgtRv (66 + 1)) (fRv (66 + 1)) = true := by
  decide +kernel
theorem wRv_67_ok : walkOkBG (cRv (67 + 1)) (tgtRv (67 + 1)) (fRv (67 + 1)) = true := by
  decide +kernel
theorem wRv_68_ok : walkOkBG (cRv (68 + 1)) (tgtRv (68 + 1)) (fRv (68 + 1)) = true := by
  decide +kernel
theorem wRv_69_ok : walkOkBG (cRv (69 + 1)) (tgtRv (69 + 1)) (fRv (69 + 1)) = true := by
  decide +kernel
theorem wRv_70_ok : walkOkBG (cRv (70 + 1)) (tgtRv (70 + 1)) (fRv (70 + 1)) = true := by
  decide +kernel
theorem wRv_71_ok : walkOkBG (cRv (71 + 1)) (tgtRv (71 + 1)) (fRv (71 + 1)) = true := by
  decide +kernel
theorem wRv_72_ok : walkOkBG (cRv (72 + 1)) (tgtRv (72 + 1)) (fRv (72 + 1)) = true := by
  decide +kernel
theorem wRv_73_ok : walkOkBG (cRv (73 + 1)) (tgtRv (73 + 1)) (fRv (73 + 1)) = true := by
  decide +kernel
theorem wRv_74_ok : walkOkBG (cRv (74 + 1)) (tgtRv (74 + 1)) (fRv (74 + 1)) = true := by
  decide +kernel
theorem wRv_75_ok : walkOkBG (cRv (75 + 1)) (tgtRv (75 + 1)) (fRv (75 + 1)) = true := by
  decide +kernel
theorem wRv_76_ok : walkOkBG (cRv (76 + 1)) (tgtRv (76 + 1)) (fRv (76 + 1)) = true := by
  decide +kernel
theorem wRv_77_ok : walkOkBG (cRv (77 + 1)) (tgtRv (77 + 1)) (fRv (77 + 1)) = true := by
  decide +kernel
theorem wRv_78_ok : walkOkBG (cRv (78 + 1)) (tgtRv (78 + 1)) (fRv (78 + 1)) = true := by
  decide +kernel
theorem wRv_79_ok : walkOkBG (cRv (79 + 1)) (tgtRv (79 + 1)) (fRv (79 + 1)) = true := by
  decide +kernel
theorem wRv_80_ok : walkOkBG (cRv (80 + 1)) (tgtRv (80 + 1)) (fRv (80 + 1)) = true := by
  decide +kernel
theorem wRv_81_ok : walkOkBG (cRv (81 + 1)) (tgtRv (81 + 1)) (fRv (81 + 1)) = true := by
  decide +kernel
theorem wRv_82_ok : walkOkBG (cRv (82 + 1)) (tgtRv (82 + 1)) (fRv (82 + 1)) = true := by
  decide +kernel
theorem wRv_83_ok : walkOkBG (cRv (83 + 1)) (tgtRv (83 + 1)) (fRv (83 + 1)) = true := by
  decide +kernel
theorem wRv_84_ok : walkOkBG (cRv (84 + 1)) (tgtRv (84 + 1)) (fRv (84 + 1)) = true := by
  decide +kernel
theorem wRv_85_ok : walkOkBG (cRv (85 + 1)) (tgtRv (85 + 1)) (fRv (85 + 1)) = true := by
  decide +kernel
theorem wRv_86_ok : walkOkBG (cRv (86 + 1)) (tgtRv (86 + 1)) (fRv (86 + 1)) = true := by
  decide +kernel
theorem wRv_87_ok : walkOkBG (cRv (87 + 1)) (tgtRv (87 + 1)) (fRv (87 + 1)) = true := by
  decide +kernel
theorem wRv_88_ok : walkOkBG (cRv (88 + 1)) (tgtRv (88 + 1)) (fRv (88 + 1)) = true := by
  decide +kernel
theorem wRv_89_ok : walkOkBG (cRv (89 + 1)) (tgtRv (89 + 1)) (fRv (89 + 1)) = true := by
  decide +kernel
theorem wRv_90_ok : walkOkBG (cRv (90 + 1)) (tgtRv (90 + 1)) (fRv (90 + 1)) = true := by
  decide +kernel
theorem wRv_91_ok : walkOkBG (cRv (91 + 1)) (tgtRv (91 + 1)) (fRv (91 + 1)) = true := by
  decide +kernel
theorem wRv_92_ok : walkOkBG (cRv (92 + 1)) (tgtRv (92 + 1)) (fRv (92 + 1)) = true := by
  decide +kernel
theorem wRv_93_ok : walkOkBG (cRv (93 + 1)) (tgtRv (93 + 1)) (fRv (93 + 1)) = true := by
  decide +kernel
theorem wRv_94_ok : walkOkBG (cRv (94 + 1)) (tgtRv (94 + 1)) (fRv (94 + 1)) = true := by
  decide +kernel
theorem wRv_95_ok : walkOkBG (cRv (95 + 1)) (tgtRv (95 + 1)) (fRv (95 + 1)) = true := by
  decide +kernel
theorem wRv_96_ok : walkOkBG (cRv (96 + 1)) (tgtRv (96 + 1)) (fRv (96 + 1)) = true := by
  decide +kernel
theorem wRv_97_ok : walkOkBG (cRv (97 + 1)) (tgtRv (97 + 1)) (fRv (97 + 1)) = true := by
  decide +kernel
theorem wRv_98_ok : walkOkBG (cRv (98 + 1)) (tgtRv (98 + 1)) (fRv (98 + 1)) = true := by
  decide +kernel
theorem wRv_99_ok : walkOkBG (cRv (99 + 1)) (tgtRv (99 + 1)) (fRv (99 + 1)) = true := by
  decide +kernel
theorem wRv_100_ok : walkOkBG (cRv (100 + 1)) (tgtRv (100 + 1)) (fRv (100 + 1)) = true := by
  decide +kernel
theorem wRv_101_ok : walkOkBG (cRv (101 + 1)) (tgtRv (101 + 1)) (fRv (101 + 1)) = true := by
  decide +kernel
theorem wRv_102_ok : walkOkBG (cRv (102 + 1)) (tgtRv (102 + 1)) (fRv (102 + 1)) = true := by
  decide +kernel
theorem wRv_103_ok : walkOkBG (cRv (103 + 1)) (tgtRv (103 + 1)) (fRv (103 + 1)) = true := by
  decide +kernel
theorem wRv_104_ok : walkOkBG (cRv (104 + 1)) (tgtRv (104 + 1)) (fRv (104 + 1)) = true := by
  decide +kernel
theorem wRv_105_ok : walkOkBG (cRv (105 + 1)) (tgtRv (105 + 1)) (fRv (105 + 1)) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build

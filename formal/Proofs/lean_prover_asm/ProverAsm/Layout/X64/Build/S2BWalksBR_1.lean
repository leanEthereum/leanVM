module

public import ProverAsm.Layout.X64.Build.S2BChkR

/-!
# `split_stack` (S2), its placements' scan: the pairs' `Vec` at `cB k`'s calls of `do_reserve_and_handle`

The family's members 53 to 105; its check from its members (`all_lt_succ`) is `S2BWalksBR`'s. Each member's walk
checked by the kernel for `fBR` (`walkB`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wBR_53_ok : walkB (cB (53 + 1)) fBR = true := by
  decide +kernel
theorem wBR_54_ok : walkB (cB (54 + 1)) fBR = true := by
  decide +kernel
theorem wBR_55_ok : walkB (cB (55 + 1)) fBR = true := by
  decide +kernel
theorem wBR_56_ok : walkB (cB (56 + 1)) fBR = true := by
  decide +kernel
theorem wBR_57_ok : walkB (cB (57 + 1)) fBR = true := by
  decide +kernel
theorem wBR_58_ok : walkB (cB (58 + 1)) fBR = true := by
  decide +kernel
theorem wBR_59_ok : walkB (cB (59 + 1)) fBR = true := by
  decide +kernel
theorem wBR_60_ok : walkB (cB (60 + 1)) fBR = true := by
  decide +kernel
theorem wBR_61_ok : walkB (cB (61 + 1)) fBR = true := by
  decide +kernel
theorem wBR_62_ok : walkB (cB (62 + 1)) fBR = true := by
  decide +kernel
theorem wBR_63_ok : walkB (cB (63 + 1)) fBR = true := by
  decide +kernel
theorem wBR_64_ok : walkB (cB (64 + 1)) fBR = true := by
  decide +kernel
theorem wBR_65_ok : walkB (cB (65 + 1)) fBR = true := by
  decide +kernel
theorem wBR_66_ok : walkB (cB (66 + 1)) fBR = true := by
  decide +kernel
theorem wBR_67_ok : walkB (cB (67 + 1)) fBR = true := by
  decide +kernel
theorem wBR_68_ok : walkB (cB (68 + 1)) fBR = true := by
  decide +kernel
theorem wBR_69_ok : walkB (cB (69 + 1)) fBR = true := by
  decide +kernel
theorem wBR_70_ok : walkB (cB (70 + 1)) fBR = true := by
  decide +kernel
theorem wBR_71_ok : walkB (cB (71 + 1)) fBR = true := by
  decide +kernel
theorem wBR_72_ok : walkB (cB (72 + 1)) fBR = true := by
  decide +kernel
theorem wBR_73_ok : walkB (cB (73 + 1)) fBR = true := by
  decide +kernel
theorem wBR_74_ok : walkB (cB (74 + 1)) fBR = true := by
  decide +kernel
theorem wBR_75_ok : walkB (cB (75 + 1)) fBR = true := by
  decide +kernel
theorem wBR_76_ok : walkB (cB (76 + 1)) fBR = true := by
  decide +kernel
theorem wBR_77_ok : walkB (cB (77 + 1)) fBR = true := by
  decide +kernel
theorem wBR_78_ok : walkB (cB (78 + 1)) fBR = true := by
  decide +kernel
theorem wBR_79_ok : walkB (cB (79 + 1)) fBR = true := by
  decide +kernel
theorem wBR_80_ok : walkB (cB (80 + 1)) fBR = true := by
  decide +kernel
theorem wBR_81_ok : walkB (cB (81 + 1)) fBR = true := by
  decide +kernel
theorem wBR_82_ok : walkB (cB (82 + 1)) fBR = true := by
  decide +kernel
theorem wBR_83_ok : walkB (cB (83 + 1)) fBR = true := by
  decide +kernel
theorem wBR_84_ok : walkB (cB (84 + 1)) fBR = true := by
  decide +kernel
theorem wBR_85_ok : walkB (cB (85 + 1)) fBR = true := by
  decide +kernel
theorem wBR_86_ok : walkB (cB (86 + 1)) fBR = true := by
  decide +kernel
theorem wBR_87_ok : walkB (cB (87 + 1)) fBR = true := by
  decide +kernel
theorem wBR_88_ok : walkB (cB (88 + 1)) fBR = true := by
  decide +kernel
theorem wBR_89_ok : walkB (cB (89 + 1)) fBR = true := by
  decide +kernel
theorem wBR_90_ok : walkB (cB (90 + 1)) fBR = true := by
  decide +kernel
theorem wBR_91_ok : walkB (cB (91 + 1)) fBR = true := by
  decide +kernel
theorem wBR_92_ok : walkB (cB (92 + 1)) fBR = true := by
  decide +kernel
theorem wBR_93_ok : walkB (cB (93 + 1)) fBR = true := by
  decide +kernel
theorem wBR_94_ok : walkB (cB (94 + 1)) fBR = true := by
  decide +kernel
theorem wBR_95_ok : walkB (cB (95 + 1)) fBR = true := by
  decide +kernel
theorem wBR_96_ok : walkB (cB (96 + 1)) fBR = true := by
  decide +kernel
theorem wBR_97_ok : walkB (cB (97 + 1)) fBR = true := by
  decide +kernel
theorem wBR_98_ok : walkB (cB (98 + 1)) fBR = true := by
  decide +kernel
theorem wBR_99_ok : walkB (cB (99 + 1)) fBR = true := by
  decide +kernel
theorem wBR_100_ok : walkB (cB (100 + 1)) fBR = true := by
  decide +kernel
theorem wBR_101_ok : walkB (cB (101 + 1)) fBR = true := by
  decide +kernel
theorem wBR_102_ok : walkB (cB (102 + 1)) fBR = true := by
  decide +kernel
theorem wBR_103_ok : walkB (cB (103 + 1)) fBR = true := by
  decide +kernel
theorem wBR_104_ok : walkB (cB (104 + 1)) fBR = true := by
  decide +kernel
theorem wBR_105_ok : walkB (cB (105 + 1)) fBR = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build

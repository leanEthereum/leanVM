module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2), its placements' scan: the scan's heads after the first stacked placement (`cB k`)

The family's members 53 to 105; its check from its members (`all_lt_succ`) is `S2BWalksB`'s.

Each walk's leaves edges (`leafOkB`).

Each walk's check is its own declaration, by the kernel in the fast form
(`walkOkB_of_F`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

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

end

end ProverAsm.Layout.X64.Build

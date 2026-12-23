module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2), its placements' scan: the pushes (`cP k`)

The family's members 53 to 105; its check from its members (`all_lt_succ`) is `S2BWalksP`'s.

Each walk's leaves edges (`leafOkB`).

Each walk's check is its own declaration, by the kernel in the fast form
(`walkOkB_of_F`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wP_53_ok : walkOkB (cP (53 + 1)) (tgtP (53 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_54_ok : walkOkB (cP (54 + 1)) (tgtP (54 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_55_ok : walkOkB (cP (55 + 1)) (tgtP (55 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_56_ok : walkOkB (cP (56 + 1)) (tgtP (56 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_57_ok : walkOkB (cP (57 + 1)) (tgtP (57 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_58_ok : walkOkB (cP (58 + 1)) (tgtP (58 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_59_ok : walkOkB (cP (59 + 1)) (tgtP (59 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_60_ok : walkOkB (cP (60 + 1)) (tgtP (60 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_61_ok : walkOkB (cP (61 + 1)) (tgtP (61 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_62_ok : walkOkB (cP (62 + 1)) (tgtP (62 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_63_ok : walkOkB (cP (63 + 1)) (tgtP (63 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_64_ok : walkOkB (cP (64 + 1)) (tgtP (64 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_65_ok : walkOkB (cP (65 + 1)) (tgtP (65 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_66_ok : walkOkB (cP (66 + 1)) (tgtP (66 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_67_ok : walkOkB (cP (67 + 1)) (tgtP (67 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_68_ok : walkOkB (cP (68 + 1)) (tgtP (68 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_69_ok : walkOkB (cP (69 + 1)) (tgtP (69 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_70_ok : walkOkB (cP (70 + 1)) (tgtP (70 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_71_ok : walkOkB (cP (71 + 1)) (tgtP (71 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_72_ok : walkOkB (cP (72 + 1)) (tgtP (72 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_73_ok : walkOkB (cP (73 + 1)) (tgtP (73 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_74_ok : walkOkB (cP (74 + 1)) (tgtP (74 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_75_ok : walkOkB (cP (75 + 1)) (tgtP (75 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_76_ok : walkOkB (cP (76 + 1)) (tgtP (76 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_77_ok : walkOkB (cP (77 + 1)) (tgtP (77 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_78_ok : walkOkB (cP (78 + 1)) (tgtP (78 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_79_ok : walkOkB (cP (79 + 1)) (tgtP (79 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_80_ok : walkOkB (cP (80 + 1)) (tgtP (80 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_81_ok : walkOkB (cP (81 + 1)) (tgtP (81 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_82_ok : walkOkB (cP (82 + 1)) (tgtP (82 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_83_ok : walkOkB (cP (83 + 1)) (tgtP (83 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_84_ok : walkOkB (cP (84 + 1)) (tgtP (84 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_85_ok : walkOkB (cP (85 + 1)) (tgtP (85 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_86_ok : walkOkB (cP (86 + 1)) (tgtP (86 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_87_ok : walkOkB (cP (87 + 1)) (tgtP (87 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_88_ok : walkOkB (cP (88 + 1)) (tgtP (88 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_89_ok : walkOkB (cP (89 + 1)) (tgtP (89 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_90_ok : walkOkB (cP (90 + 1)) (tgtP (90 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_91_ok : walkOkB (cP (91 + 1)) (tgtP (91 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_92_ok : walkOkB (cP (92 + 1)) (tgtP (92 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_93_ok : walkOkB (cP (93 + 1)) (tgtP (93 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_94_ok : walkOkB (cP (94 + 1)) (tgtP (94 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_95_ok : walkOkB (cP (95 + 1)) (tgtP (95 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_96_ok : walkOkB (cP (96 + 1)) (tgtP (96 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_97_ok : walkOkB (cP (97 + 1)) (tgtP (97 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_98_ok : walkOkB (cP (98 + 1)) (tgtP (98 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_99_ok : walkOkB (cP (99 + 1)) (tgtP (99 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_100_ok : walkOkB (cP (100 + 1)) (tgtP (100 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_101_ok : walkOkB (cP (101 + 1)) (tgtP (101 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_102_ok : walkOkB (cP (102 + 1)) (tgtP (102 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_103_ok : walkOkB (cP (103 + 1)) (tgtP (103 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_104_ok : walkOkB (cP (104 + 1)) (tgtP (104 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_105_ok : walkOkB (cP (105 + 1)) (tgtP (105 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)

end

end ProverAsm.Layout.X64.Build

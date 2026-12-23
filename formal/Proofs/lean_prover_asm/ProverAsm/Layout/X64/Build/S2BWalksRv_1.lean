module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2), its placements' scan: the growths' returns (`cRv k`)

The family's members 53 to 105; its check from its members (`all_lt_succ`) is `S2BWalksRv`'s.

Each walk's leaves edges (`leafOkB`).

Each walk's check is its own declaration, by the kernel in the fast form
(`walkOkB_of_F`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wRv_53_ok : walkOkB (cRv (53 + 1)) (tgtRv (53 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_54_ok : walkOkB (cRv (54 + 1)) (tgtRv (54 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_55_ok : walkOkB (cRv (55 + 1)) (tgtRv (55 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_56_ok : walkOkB (cRv (56 + 1)) (tgtRv (56 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_57_ok : walkOkB (cRv (57 + 1)) (tgtRv (57 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_58_ok : walkOkB (cRv (58 + 1)) (tgtRv (58 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_59_ok : walkOkB (cRv (59 + 1)) (tgtRv (59 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_60_ok : walkOkB (cRv (60 + 1)) (tgtRv (60 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_61_ok : walkOkB (cRv (61 + 1)) (tgtRv (61 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_62_ok : walkOkB (cRv (62 + 1)) (tgtRv (62 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_63_ok : walkOkB (cRv (63 + 1)) (tgtRv (63 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_64_ok : walkOkB (cRv (64 + 1)) (tgtRv (64 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_65_ok : walkOkB (cRv (65 + 1)) (tgtRv (65 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_66_ok : walkOkB (cRv (66 + 1)) (tgtRv (66 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_67_ok : walkOkB (cRv (67 + 1)) (tgtRv (67 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_68_ok : walkOkB (cRv (68 + 1)) (tgtRv (68 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_69_ok : walkOkB (cRv (69 + 1)) (tgtRv (69 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_70_ok : walkOkB (cRv (70 + 1)) (tgtRv (70 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_71_ok : walkOkB (cRv (71 + 1)) (tgtRv (71 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_72_ok : walkOkB (cRv (72 + 1)) (tgtRv (72 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_73_ok : walkOkB (cRv (73 + 1)) (tgtRv (73 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_74_ok : walkOkB (cRv (74 + 1)) (tgtRv (74 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_75_ok : walkOkB (cRv (75 + 1)) (tgtRv (75 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_76_ok : walkOkB (cRv (76 + 1)) (tgtRv (76 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_77_ok : walkOkB (cRv (77 + 1)) (tgtRv (77 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_78_ok : walkOkB (cRv (78 + 1)) (tgtRv (78 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_79_ok : walkOkB (cRv (79 + 1)) (tgtRv (79 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_80_ok : walkOkB (cRv (80 + 1)) (tgtRv (80 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_81_ok : walkOkB (cRv (81 + 1)) (tgtRv (81 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_82_ok : walkOkB (cRv (82 + 1)) (tgtRv (82 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_83_ok : walkOkB (cRv (83 + 1)) (tgtRv (83 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_84_ok : walkOkB (cRv (84 + 1)) (tgtRv (84 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_85_ok : walkOkB (cRv (85 + 1)) (tgtRv (85 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_86_ok : walkOkB (cRv (86 + 1)) (tgtRv (86 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_87_ok : walkOkB (cRv (87 + 1)) (tgtRv (87 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_88_ok : walkOkB (cRv (88 + 1)) (tgtRv (88 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_89_ok : walkOkB (cRv (89 + 1)) (tgtRv (89 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_90_ok : walkOkB (cRv (90 + 1)) (tgtRv (90 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_91_ok : walkOkB (cRv (91 + 1)) (tgtRv (91 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_92_ok : walkOkB (cRv (92 + 1)) (tgtRv (92 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_93_ok : walkOkB (cRv (93 + 1)) (tgtRv (93 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_94_ok : walkOkB (cRv (94 + 1)) (tgtRv (94 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_95_ok : walkOkB (cRv (95 + 1)) (tgtRv (95 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_96_ok : walkOkB (cRv (96 + 1)) (tgtRv (96 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_97_ok : walkOkB (cRv (97 + 1)) (tgtRv (97 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_98_ok : walkOkB (cRv (98 + 1)) (tgtRv (98 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_99_ok : walkOkB (cRv (99 + 1)) (tgtRv (99 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_100_ok : walkOkB (cRv (100 + 1)) (tgtRv (100 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_101_ok : walkOkB (cRv (101 + 1)) (tgtRv (101 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_102_ok : walkOkB (cRv (102 + 1)) (tgtRv (102 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_103_ok : walkOkB (cRv (103 + 1)) (tgtRv (103 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_104_ok : walkOkB (cRv (104 + 1)) (tgtRv (104 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_105_ok : walkOkB (cRv (105 + 1)) (tgtRv (105 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)

end

end ProverAsm.Layout.X64.Build

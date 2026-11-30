module

public import X86.Pilot.GrowOne
public meta import X86.Pilot.GrowOne
public import X86.Code.F.Grow_one_62a63721
public import X86.Code.F.Grow_one_8ca521be
public import X86.Code.F.Grow_one_6cafa6ef
public import X86.Code.F.Grow_one_d7cb9efa
public import X86.Code.F.Grow_one_0d50c0d9
public import X86.Code.F.Grow_one_8b4edc08
public import X86.Code.F.Grow_one_573fc22c
public import X86.Code.F.Grow_one_5ef4cd15
public import X86.Code.F.Grow_one_6984a4ee
public import X86.Code.F.Grow_one_313e1134
public import X86.Code.F.Grow_one_24935e26
public import X86.Code.F.Grow_one_a036cbc7
public import X86.Code.F.Grow_one_13f9e4e2
public import X86.Code.F.Grow_one_a401a984
public import X86.Code.F.Grow_one_f0b66d40
public import X86.Code.F.Grow_one_ba66cf3c
public import X86.Code.F.Grow_one_b99442c3
public import X86.Code.F.Grow_one_f19d0524
public import X86.Code.F.Grow_one_f2a3cb2c
public import X86.Code.F.Grow_one_82aff3aa
public import X86.Code.F.Grow_one_ae6c9d96
public meta import X86.Code.F.Grow_one_62a63721
public meta import X86.Code.F.Grow_one_8ca521be
public meta import X86.Code.F.Grow_one_6cafa6ef
public meta import X86.Code.F.Grow_one_d7cb9efa
public meta import X86.Code.F.Grow_one_0d50c0d9
public meta import X86.Code.F.Grow_one_8b4edc08
public meta import X86.Code.F.Grow_one_573fc22c
public meta import X86.Code.F.Grow_one_5ef4cd15
public meta import X86.Code.F.Grow_one_6984a4ee
public meta import X86.Code.F.Grow_one_313e1134
public meta import X86.Code.F.Grow_one_24935e26
public meta import X86.Code.F.Grow_one_a036cbc7
public meta import X86.Code.F.Grow_one_13f9e4e2
public meta import X86.Code.F.Grow_one_a401a984
public meta import X86.Code.F.Grow_one_f0b66d40
public meta import X86.Code.F.Grow_one_ba66cf3c
public meta import X86.Code.F.Grow_one_b99442c3
public meta import X86.Code.F.Grow_one_f19d0524
public meta import X86.Code.F.Grow_one_f2a3cb2c
public meta import X86.Code.F.Grow_one_82aff3aa
public meta import X86.Code.F.Grow_one_ae6c9d96
public meta import X86.Sym

/-!
# `RawVec::grow_one`'s copies

Each copy's walk to its call, decided against `callOk` with its alignment and size, and its walk back, decided equal
to the reference copy's.
-/

namespace X86.Pilot.GrowOne

open X86.Sym

@[expose] public section

sym_walk g1 := run X86.Code.F.Grow_one_62a63721.code X86.Code.F.Grow_one_62a63721.jumps [] 0 SA
theorem g1_ok : callOk 8 24 g1.S0 = true := by decide +kernel

sym_walk g2 := run X86.Code.F.Grow_one_8ca521be.code X86.Code.F.Grow_one_8ca521be.jumps [] 0 SA
theorem g2_ok : callOk 8 48 g2.S0 = true := by decide +kernel
theorem g2_b : run X86.Code.F.Grow_one_8ca521be.code X86.Code.F.Grow_one_8ca521be.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g3 := run X86.Code.F.Grow_one_6cafa6ef.code X86.Code.F.Grow_one_6cafa6ef.jumps [] 0 SA
theorem g3_ok : callOk 1 64 g3.S0 = true := by decide +kernel
theorem g3_b : run X86.Code.F.Grow_one_6cafa6ef.code X86.Code.F.Grow_one_6cafa6ef.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g5 := run X86.Code.F.Grow_one_d7cb9efa.code X86.Code.F.Grow_one_d7cb9efa.jumps [] 0 SA
theorem g5_ok : callOk 8 32 g5.S0 = true := by decide +kernel
theorem g5_b : run X86.Code.F.Grow_one_d7cb9efa.code X86.Code.F.Grow_one_d7cb9efa.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g6 := run X86.Code.F.Grow_one_0d50c0d9.code X86.Code.F.Grow_one_0d50c0d9.jumps [] 0 SA
theorem g6_ok : callOk 8 40 g6.S0 = true := by decide +kernel
theorem g6_b : run X86.Code.F.Grow_one_0d50c0d9.code X86.Code.F.Grow_one_0d50c0d9.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g7 := run X86.Code.F.Grow_one_8b4edc08.code X86.Code.F.Grow_one_8b4edc08.jumps [] 0 SA
theorem g7_ok : callOk 4 7804 g7.S0 = true := by decide +kernel
theorem g7_b : run X86.Code.F.Grow_one_8b4edc08.code X86.Code.F.Grow_one_8b4edc08.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g8 := run X86.Code.F.Grow_one_573fc22c.code X86.Code.F.Grow_one_573fc22c.jumps [] 0 SA
theorem g8_ok : callOk 4 2468 g8.S0 = true := by decide +kernel
theorem g8_b : run X86.Code.F.Grow_one_573fc22c.code X86.Code.F.Grow_one_573fc22c.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g9 := run X86.Code.F.Grow_one_5ef4cd15.code X86.Code.F.Grow_one_5ef4cd15.jumps [] 0 SA
theorem g9_ok : callOk 8 160 g9.S0 = true := by decide +kernel
theorem g9_b : run X86.Code.F.Grow_one_5ef4cd15.code X86.Code.F.Grow_one_5ef4cd15.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g10 := run X86.Code.F.Grow_one_6984a4ee.code X86.Code.F.Grow_one_6984a4ee.jumps [] 0 SA
theorem g10_ok : callOk 4 4 g10.S0 = true := by decide +kernel
theorem g10_b : run X86.Code.F.Grow_one_6984a4ee.code X86.Code.F.Grow_one_6984a4ee.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g11 := run X86.Code.F.Grow_one_313e1134.code X86.Code.F.Grow_one_313e1134.jumps [] 0 SA
theorem g11_ok : callOk 8 40 g11.S0 = true := by decide +kernel
theorem g11_b : run X86.Code.F.Grow_one_313e1134.code X86.Code.F.Grow_one_313e1134.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g12 := run X86.Code.F.Grow_one_24935e26.code X86.Code.F.Grow_one_24935e26.jumps [] 0 SA
theorem g12_ok : callOk 8 16 g12.S0 = true := by decide +kernel
theorem g12_b : run X86.Code.F.Grow_one_24935e26.code X86.Code.F.Grow_one_24935e26.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g13 := run X86.Code.F.Grow_one_a036cbc7.code X86.Code.F.Grow_one_a036cbc7.jumps [] 0 SA
theorem g13_ok : callOk 8 64 g13.S0 = true := by decide +kernel
theorem g13_b : run X86.Code.F.Grow_one_a036cbc7.code X86.Code.F.Grow_one_a036cbc7.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g14 := run X86.Code.F.Grow_one_13f9e4e2.code X86.Code.F.Grow_one_13f9e4e2.jumps [] 0 SA
theorem g14_ok : callOk 8 48 g14.S0 = true := by decide +kernel
theorem g14_b : run X86.Code.F.Grow_one_13f9e4e2.code X86.Code.F.Grow_one_13f9e4e2.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g15 := run X86.Code.F.Grow_one_a401a984.code X86.Code.F.Grow_one_a401a984.jumps [] 0 SA
theorem g15_ok : callOk 8 80 g15.S0 = true := by decide +kernel
theorem g15_b : run X86.Code.F.Grow_one_a401a984.code X86.Code.F.Grow_one_a401a984.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g16 := run X86.Code.F.Grow_one_f0b66d40.code X86.Code.F.Grow_one_f0b66d40.jumps [] 0 SA
theorem g16_ok : callOk 8 32 g16.S0 = true := by decide +kernel
theorem g16_b : run X86.Code.F.Grow_one_f0b66d40.code X86.Code.F.Grow_one_f0b66d40.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g17 := run X86.Code.F.Grow_one_ba66cf3c.code X86.Code.F.Grow_one_ba66cf3c.jumps [] 0 SA
theorem g17_ok : callOk 4 8 g17.S0 = true := by decide +kernel
theorem g17_b : run X86.Code.F.Grow_one_ba66cf3c.code X86.Code.F.Grow_one_ba66cf3c.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g18 := run X86.Code.F.Grow_one_b99442c3.code X86.Code.F.Grow_one_b99442c3.jumps [] 0 SA
theorem g18_ok : callOk 8 24 g18.S0 = true := by decide +kernel
theorem g18_b : run X86.Code.F.Grow_one_b99442c3.code X86.Code.F.Grow_one_b99442c3.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g19 := run X86.Code.F.Grow_one_f19d0524.code X86.Code.F.Grow_one_f19d0524.jumps [] 0 SA
theorem g19_ok : callOk 8 88 g19.S0 = true := by decide +kernel
theorem g19_b : run X86.Code.F.Grow_one_f19d0524.code X86.Code.F.Grow_one_f19d0524.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g20 := run X86.Code.F.Grow_one_f2a3cb2c.code X86.Code.F.Grow_one_f2a3cb2c.jumps [] 0 SA
theorem g20_ok : callOk 8 1048 g20.S0 = true := by decide +kernel
theorem g20_b : run X86.Code.F.Grow_one_f2a3cb2c.code X86.Code.F.Grow_one_f2a3cb2c.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g23 := run X86.Code.F.Grow_one_82aff3aa.code X86.Code.F.Grow_one_82aff3aa.jumps [] 0 SA
theorem g23_ok : callOk 8 56 g23.S0 = true := by decide +kernel
theorem g23_b : run X86.Code.F.Grow_one_82aff3aa.code X86.Code.F.Grow_one_82aff3aa.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g24 := run X86.Code.F.Grow_one_ae6c9d96.code X86.Code.F.Grow_one_ae6c9d96.jumps [] 0 SA
theorem g24_ok : callOk 8 8 g24.S0 = true := by decide +kernel
theorem g24_b : run X86.Code.F.Grow_one_ae6c9d96.code X86.Code.F.Grow_one_ae6c9d96.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

end

end X86.Pilot.GrowOne

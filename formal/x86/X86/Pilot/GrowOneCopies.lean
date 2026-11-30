module

public import X86.Pilot.GrowOne
public meta import X86.Pilot.GrowOne
public import X86.Code.F.Grow_one
public import X86.Code.F.Grow_one_2
public import X86.Code.F.Grow_one_3
public import X86.Code.F.Grow_one_5
public import X86.Code.F.Grow_one_6
public import X86.Code.F.Grow_one_7
public import X86.Code.F.Grow_one_8
public import X86.Code.F.Grow_one_9
public import X86.Code.F.Grow_one_10
public import X86.Code.F.Grow_one_11
public import X86.Code.F.Grow_one_12
public import X86.Code.F.Grow_one_13
public import X86.Code.F.Grow_one_14
public import X86.Code.F.Grow_one_16
public import X86.Code.F.Grow_one_15
public import X86.Code.F.Grow_one_17
public import X86.Code.F.Grow_one_18
public import X86.Code.F.Grow_one_19
public import X86.Code.F.Grow_one_20
public import X86.Code.F.Grow_one_22
public import X86.Code.F.Grow_one_23
public meta import X86.Code.F.Grow_one
public meta import X86.Code.F.Grow_one_2
public meta import X86.Code.F.Grow_one_3
public meta import X86.Code.F.Grow_one_5
public meta import X86.Code.F.Grow_one_6
public meta import X86.Code.F.Grow_one_7
public meta import X86.Code.F.Grow_one_8
public meta import X86.Code.F.Grow_one_9
public meta import X86.Code.F.Grow_one_10
public meta import X86.Code.F.Grow_one_11
public meta import X86.Code.F.Grow_one_12
public meta import X86.Code.F.Grow_one_13
public meta import X86.Code.F.Grow_one_14
public meta import X86.Code.F.Grow_one_16
public meta import X86.Code.F.Grow_one_15
public meta import X86.Code.F.Grow_one_17
public meta import X86.Code.F.Grow_one_18
public meta import X86.Code.F.Grow_one_19
public meta import X86.Code.F.Grow_one_20
public meta import X86.Code.F.Grow_one_22
public meta import X86.Code.F.Grow_one_23
public meta import X86.Sym

/-!
# `RawVec::grow_one`'s copies

Each copy's walk to its call, decided against `callOk` with its alignment and size, and its walk back, decided equal
to the reference copy's.
-/

namespace X86.Pilot.GrowOne

open X86.Sym

@[expose] public section

sym_walk g1 := run X86.Code.F.Grow_one.code X86.Code.F.Grow_one.jumps [] 0 SA
theorem g1_ok : callOk 8 24 g1.S0 = true := by decide +kernel

sym_walk g2 := run X86.Code.F.Grow_one_2.code X86.Code.F.Grow_one_2.jumps [] 0 SA
theorem g2_ok : callOk 8 48 g2.S0 = true := by decide +kernel
theorem g2_b : run X86.Code.F.Grow_one_2.code X86.Code.F.Grow_one_2.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g3 := run X86.Code.F.Grow_one_3.code X86.Code.F.Grow_one_3.jumps [] 0 SA
theorem g3_ok : callOk 1 64 g3.S0 = true := by decide +kernel
theorem g3_b : run X86.Code.F.Grow_one_3.code X86.Code.F.Grow_one_3.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g5 := run X86.Code.F.Grow_one_5.code X86.Code.F.Grow_one_5.jumps [] 0 SA
theorem g5_ok : callOk 8 32 g5.S0 = true := by decide +kernel
theorem g5_b : run X86.Code.F.Grow_one_5.code X86.Code.F.Grow_one_5.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g6 := run X86.Code.F.Grow_one_6.code X86.Code.F.Grow_one_6.jumps [] 0 SA
theorem g6_ok : callOk 8 40 g6.S0 = true := by decide +kernel
theorem g6_b : run X86.Code.F.Grow_one_6.code X86.Code.F.Grow_one_6.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g7 := run X86.Code.F.Grow_one_7.code X86.Code.F.Grow_one_7.jumps [] 0 SA
theorem g7_ok : callOk 4 7804 g7.S0 = true := by decide +kernel
theorem g7_b : run X86.Code.F.Grow_one_7.code X86.Code.F.Grow_one_7.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g8 := run X86.Code.F.Grow_one_8.code X86.Code.F.Grow_one_8.jumps [] 0 SA
theorem g8_ok : callOk 4 2468 g8.S0 = true := by decide +kernel
theorem g8_b : run X86.Code.F.Grow_one_8.code X86.Code.F.Grow_one_8.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g9 := run X86.Code.F.Grow_one_9.code X86.Code.F.Grow_one_9.jumps [] 0 SA
theorem g9_ok : callOk 8 160 g9.S0 = true := by decide +kernel
theorem g9_b : run X86.Code.F.Grow_one_9.code X86.Code.F.Grow_one_9.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g10 := run X86.Code.F.Grow_one_10.code X86.Code.F.Grow_one_10.jumps [] 0 SA
theorem g10_ok : callOk 4 4 g10.S0 = true := by decide +kernel
theorem g10_b : run X86.Code.F.Grow_one_10.code X86.Code.F.Grow_one_10.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g11 := run X86.Code.F.Grow_one_11.code X86.Code.F.Grow_one_11.jumps [] 0 SA
theorem g11_ok : callOk 8 40 g11.S0 = true := by decide +kernel
theorem g11_b : run X86.Code.F.Grow_one_11.code X86.Code.F.Grow_one_11.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g12 := run X86.Code.F.Grow_one_12.code X86.Code.F.Grow_one_12.jumps [] 0 SA
theorem g12_ok : callOk 8 16 g12.S0 = true := by decide +kernel
theorem g12_b : run X86.Code.F.Grow_one_12.code X86.Code.F.Grow_one_12.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g13 := run X86.Code.F.Grow_one_13.code X86.Code.F.Grow_one_13.jumps [] 0 SA
theorem g13_ok : callOk 8 64 g13.S0 = true := by decide +kernel
theorem g13_b : run X86.Code.F.Grow_one_13.code X86.Code.F.Grow_one_13.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g14 := run X86.Code.F.Grow_one_14.code X86.Code.F.Grow_one_14.jumps [] 0 SA
theorem g14_ok : callOk 8 48 g14.S0 = true := by decide +kernel
theorem g14_b : run X86.Code.F.Grow_one_14.code X86.Code.F.Grow_one_14.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g15 := run X86.Code.F.Grow_one_16.code X86.Code.F.Grow_one_16.jumps [] 0 SA
theorem g15_ok : callOk 8 80 g15.S0 = true := by decide +kernel
theorem g15_b : run X86.Code.F.Grow_one_16.code X86.Code.F.Grow_one_16.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g16 := run X86.Code.F.Grow_one_15.code X86.Code.F.Grow_one_15.jumps [] 0 SA
theorem g16_ok : callOk 8 32 g16.S0 = true := by decide +kernel
theorem g16_b : run X86.Code.F.Grow_one_15.code X86.Code.F.Grow_one_15.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g17 := run X86.Code.F.Grow_one_17.code X86.Code.F.Grow_one_17.jumps [] 0 SA
theorem g17_ok : callOk 4 8 g17.S0 = true := by decide +kernel
theorem g17_b : run X86.Code.F.Grow_one_17.code X86.Code.F.Grow_one_17.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g18 := run X86.Code.F.Grow_one_18.code X86.Code.F.Grow_one_18.jumps [] 0 SA
theorem g18_ok : callOk 8 24 g18.S0 = true := by decide +kernel
theorem g18_b : run X86.Code.F.Grow_one_18.code X86.Code.F.Grow_one_18.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g19 := run X86.Code.F.Grow_one_19.code X86.Code.F.Grow_one_19.jumps [] 0 SA
theorem g19_ok : callOk 8 88 g19.S0 = true := by decide +kernel
theorem g19_b : run X86.Code.F.Grow_one_19.code X86.Code.F.Grow_one_19.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g20 := run X86.Code.F.Grow_one_20.code X86.Code.F.Grow_one_20.jumps [] 0 SA
theorem g20_ok : callOk 8 1048 g20.S0 = true := by decide +kernel
theorem g20_b : run X86.Code.F.Grow_one_20.code X86.Code.F.Grow_one_20.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g23 := run X86.Code.F.Grow_one_22.code X86.Code.F.Grow_one_22.jumps [] 0 SA
theorem g23_ok : callOk 8 56 g23.S0 = true := by decide +kernel
theorem g23_b : run X86.Code.F.Grow_one_22.code X86.Code.F.Grow_one_22.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

sym_walk g24 := run X86.Code.F.Grow_one_23.code X86.Code.F.Grow_one_23.jumps [] 0 SA
theorem g24_ok : callOk 8 8 g24.S0 = true := by decide +kernel
theorem g24_b : run X86.Code.F.Grow_one_23.code X86.Code.F.Grow_one_23.jumps [] 7 SB =
    run rc rj [] 7 SB := by decide +kernel

end

end X86.Pilot.GrowOne

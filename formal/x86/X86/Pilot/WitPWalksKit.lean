module

public import X86.Spec.Kit

/-!
# `Witness::prove`'s walks: shared definitions

The registers a state keeps, and the long labels the walks name (`walkgen`'s draft, labels named to keep lines
short). -/

namespace X86.Pilot.WitPWalksKit

open X86.Sym

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def lab0 : Label :=
  "_RINvNvMCs48I2BCgYXOC_15stable_parallelNtB5_4Task3new4callNCINvB5_8for_eachNCINvB5_11map_collectNtNt\
    NtCskB3gjX9qNab_17stable_primitives5field8gf2_64x24F128NCINvB5_6filledB1v_E0E0E0ECs11sAhps5gAM_17sta\
    ble_keccak_gkr"

def lab1 : Label :=
  "_RINvNvMCs48I2BCgYXOC_15stable_parallelNtB5_4Task3new4callNCINvB5_8for_eachNCINvB5_11map_collectTINt\
    NtCsaWpKMZoDXGk_5alloc3vec3VecyEIB1x_NtNtNtNtCskB3gjX9qNab_17stable_primitives5field5lanes3x864Acc8E\
    ENCINvB5_11fold_reduceB1v_NCNvNtCs11sAhps5gAM_17stable_keccak_gkr7product10polynomial0NCB3D_s_0NCB3D\
    _s0_0E0E0E0EB3H_"

def lab2 : Label :=
  "_RINvNvMCs48I2BCgYXOC_15stable_parallelNtB5_4Task3new4callNCINvB5_8for_eachNCINvB5_11map_collectANtN\
    tNtCskB3gjX9qNab_17stable_primitives5field8gf2_64x213F128Unreducedja2_NCINvB5_11fold_reduceB1v_NCNvN\
    tCs11sAhps5gAM_17stable_keccak_gkr4skip4sums0NCB38_s_0NCB38_s0_0E0E0E0EB3c_"

def lab3 : Label :=
  "_RINvNvMCs48I2BCgYXOC_15stable_parallelNtB5_4Task3new4callNCINvB5_8for_eachNCINvB5_10chunks_mutNtNtN\
    tCskB3gjX9qNab_17stable_primitives5field8gf2_64x24F128NCNvNtCs11sAhps5gAM_17stable_keccak_gkr4open6s\
    lices0E0E0EB2x_"

end

end X86.Pilot.WitPWalksKit

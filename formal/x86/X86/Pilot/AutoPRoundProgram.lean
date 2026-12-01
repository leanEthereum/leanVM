module

public import X86.Auto.PRound
public import X86.Pilot.AutoLayerMulAddProgram

/-!
# `keccak_gkr::layer::position_round` in the program (X86/Auto)

`Layer_position_round_e793e44d`, its contract as views (`Auto.PRound.PreV`/`PostV`): the four coefficients of the
sum over the chunks of eight `F128`s of `t` of `line(0) (kappa line(1) + [kappa + line(2)[0], line(2)[1]] line(3))`;
`layer::mul_add` by its program theorem (`X86.Pilot.layerMulAddAuto`).
-/

namespace X86.Pilot

@[expose] public section

/-- **`layer::position_round`**, its contract as views. -/
theorem positionRoundV [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Layer_position_round_e793e44d.offset) Auto.PRound.PreV Auto.PRound.PostV :=
  Auto.PRound.spec (X86.Code.F.Layer_position_round_e793e44d.placed h)
    (Spec.at_entry (X86.Code.F.Layer_mul_add_db2c0601.placed h) X86.Code.F.Layer_mul_add_db2c0601.entry_at
      (layerMulAddAuto h))

end

end X86.Pilot

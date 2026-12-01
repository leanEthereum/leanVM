module

public import X86.Pilot.NewCall0Steps3

/-!
# `__aggregate_with`'s witness task (`New_call`): the contract

The loop over `s..e`, joined by the entry (`NewCall0Steps1`) and the store (`NewCall0Steps3`), given the turn
(`NewCall0Model.TurnOk`, from directive 42 to 1628) for an extra precondition `P`, a slot's meaning `RV` and its
blocks `BL`; the turn from the three branches (`ChildOk`, `XmssOk`, `SphOk`).
-/

namespace X86.Pilot.NewCall0Spec

open X86.Sym X86.Code.F.New_call_8b9d0ddb X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0Steps3

@[expose] public section

variable [AllocModel] [XHostV]

end

end X86.Pilot.NewCall0Spec

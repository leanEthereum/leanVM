module

public import X86.Pilot.NewCall0Model
public import X86.Pilot.DispatchAlloc

/-!
# `New_call`'s registry clause as `dispatch` reads it

`NewCall0Model.Post`'s third conjunct is `DispatchAlloc.RegKept`, the registry clause of `TaskOutA`.
-/

namespace X86.Pilot.NewCall0Model

@[expose] public section

/-- **The task keeps the registry's entries at its entry's data bytes** (`TaskOutA`'s `RegKept`). -/
theorem Post.regKept [AllocModel] {RV : SlotV} {BL : SlotB} {m m' : MachineData} (h : Post RV BL m m') :
    DispatchAlloc.RegKept m m' :=
  h.2.2.1

end

end X86.Pilot.NewCall0Model

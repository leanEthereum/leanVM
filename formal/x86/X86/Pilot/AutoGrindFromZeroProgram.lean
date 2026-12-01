module

public import X86.Auto.GrZ
public import X86.Code.Placed

/-!
# `grind_from` at `bits = 0` in the program

`Grind_from_9406dc17` with `bits = 0`: `None`, only its frame written (`GrZ.spec` at its address). `round` calls it so.
-/

namespace X86.Pilot

@[expose] public section

/-- `FiatShamirState::grind_from(self, 0, _)` is `None`. -/
theorem grindFromZero [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Grind_from_9406dc17.offset) X86.Auto.GrZ.Pre X86.Auto.GrZ.Post :=
  X86.Auto.GrZ.spec (X86.Code.F.Grind_from_9406dc17.placed h)

end

end X86.Pilot

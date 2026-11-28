module

public import X86.Pilot.FieldAxpy
public import X86.Code.Placed

/-!
# The pilots' contracts in the program

Each contract holds wherever its function and callees are placed (`Placed`); in the program the binary is (a
`Host` whose program is `X86.Code.prog`), every function is placed where it sits (`X86.Code.F.<Fn>.placed`), so the
contract holds at its function's address with nothing left to assume.
-/

namespace X86.Pilot

@[expose] public section

/-- `field::axpy`'s contract at its address in the program. -/
theorem fieldAxpy [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Field_axpy.offset) FieldAxpy.Pre FieldAxpy.Post :=
  FieldAxpy.spec (X86.Code.F.Field_axpy.placed h) (X86.Code.F.Field_mul.placed h)

end

end X86.Pilot

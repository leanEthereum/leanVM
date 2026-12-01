module

public import X86.Auto.ETS
public import X86.Code.Placed

/-!
# `multilinear::eq_table_serial` in the program (X86/Auto)

`Multilinear_eq_table_serial_5b3c2f89` by `Auto.ETS.spec`: `lanes::x86::mul` by its program theorem (`FieldMul.specX`),
`calloc` libc's (never null).
-/

namespace X86.Pilot

@[expose] public section

/-- **`multilinear::eq_table_serial`**: its contract (`Auto.ETS`) at its address in the program. -/
theorem eqTableSerialAuto [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Multilinear_eq_table_serial_5b3c2f89.offset) Auto.ETS.Pre Auto.ETS.Post :=
  Auto.ETS.spec (X86.Code.F.Multilinear_eq_table_serial_5b3c2f89.placed h) hlibc
    (Spec.at_entry (X86.Code.F.X86_mul_b93ad682.placed h) X86.Code.F.X86_mul_b93ad682.entry_at
      (FieldMul.specX (X86.Code.F.X86_mul_b93ad682.placed h)))

end

end X86.Pilot

module

public import X86.Pilot.SweepHint6Program
public import X86.Pilot.SweepBumpProgram
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.ExecScalarsSetOk
public import X86.Pilot.ExecScalarsRowOk
public import X86.Pilot.ExecScalarsXorOk
public import X86.Pilot.ExecScalarsMulOk
public import X86.Code.F.Field_mul
public import X86.Pilot.SweepReadSProgram
public import X86.Code.F.Grow_amortized_2
public import X86.Code.Placed

/-!
# `cpu::execute::execute_scalars`' steps in the program

The steps whose callees' contracts are proved, with them discharged: `SET`'s arm (`Mem::put` by `putSpec`,
`bump_access_counts`), `XOR`'s (also `Mem::read` by `readSpec`), `MUL`'s (also `field::mul` by `fieldMul`; the
back-solve's step and the product's law still taken) and the row (`grow_amortized`, `memcpy`), libc's allocator
succeeding.
-/

namespace X86.Pilot.ExecScalarsProgram

open X86 X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemSpec

@[expose] public section

variable [XHost] [AllocModel]

/-- **`SET`'s arm** in the program. -/
theorem setOkP {S : Sem} (GR : GRep S) (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    SetOk GR X86.Code.F.Execute_execute_scalars.offset :=
  ExecScalarsSetOk.setOk GR (X86.Code.F.Execute_execute_scalars.placed h) (putSpec h hlibc)
    (bumpAccessCounts h hlibc)

/-- **The row and the back edge** in the program. -/
theorem rowOkP {S : Sem} (GR : GRep S) (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    RowOk GR X86.Code.F.Execute_execute_scalars.offset :=
  ExecScalarsRowOk.rowOk GR (X86.Code.F.Execute_execute_scalars.placed h)
    (Spec.at_entry (X86.Code.F.Grow_amortized_2.placed h) X86.Code.F.Grow_amortized_2.entry_at
      (GrowNN.growAmortized3 h hlibc))
    (X86.Pilot.memcpy h)

/-- **`XOR`'s arm** in the program. -/
theorem xorOkP {S : Sem} (GR : GRep S) (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    XorOk GR X86.Code.F.Execute_execute_scalars.offset :=
  ExecScalarsXorOk.xorOk GR (X86.Code.F.Execute_execute_scalars.placed h) (readSpec h hlibc) (putSpec h hlibc)
    (bumpAccessCounts h hlibc)

/-- **`MUL`'s arm** in the program, given the back-solve's step and the model's product law. -/
theorem mulOkP {S : Sem} (GR : GRep S) (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hlaw : ExecScalarsMulDefs.MulLaw S)
    (hback : ExecScalarsMulDefs.MulBackOk GR X86.Code.F.Execute_execute_scalars.offset) :
    MulOk GR X86.Code.F.Execute_execute_scalars.offset :=
  ExecScalarsMulOk.mulOk GR (X86.Code.F.Execute_execute_scalars.placed h) (readSpec h hlibc) (putSpec h hlibc)
    (bumpAccessCounts h hlibc)
    (Spec.at_entry (X86.Code.F.Field_mul.placed h) X86.Code.F.Field_mul.entry_at (fieldMul h)) hlaw hback

end

end X86.Pilot.ExecScalarsProgram

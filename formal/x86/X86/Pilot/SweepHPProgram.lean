module

public import X86.Pilot.Program
public import X86.Code.Placed
public import X86.Pilot.EqTableSerialTS

/-!
# Sweep HP in the program

`primitives::multilinear::eq_table_serial` (`Multilinear_eq_table_serial`) by `EqTableSerial.spec`, libc's `calloc`
succeeding; and as `aggregate_deferred_claims` assumes it (`ADCallees.EqTS`, `EqTableSerial.eqTS`).
-/

namespace X86.Pilot

@[expose] public section

/-- `primitives::multilinear::eq_table_serial(r)`: its contract at its address in the program, `calloc` libc's. -/
theorem eqTableSerial [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Multilinear_eq_table_serial.offset) EqTableSerial.Pre EqTableSerial.Post :=
  EqTableSerial.spec (X86.Code.F.Multilinear_eq_table_serial.placed h) hlibc.callocOk

/-- `eq_table_serial(r)` as `ADCallees.EqTS` states it, given `EqTableSerial.TSExtra`. -/
theorem eqTableSerialTS [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Multilinear_eq_table_serial.offset)
      (fun m => ADCallees.EqTS.Pre 48 m ∧ EqTableSerial.TSExtra m) (ADCallees.EqTS.Post 48) :=
  EqTableSerial.eqTS (eqTableSerial h hlibc)

end

end X86.Pilot

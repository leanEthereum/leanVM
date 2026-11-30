module

public import X86.Pilot.Program
public import X86.Pilot.EqTabSpec
public import X86.Pilot.SweepHPProgram
public import X86.Pilot.SweepUProgram
public import X86.Code.F.Multilinear_eq_table
public import X86.Code.F.Multilinear_eq_table_serial
public import X86.Code.F.New_call_38
public import X86.Pilot.EqSumsSpec
public import X86.Code.F.Multilinear_eq_sums
public import X86.Code.F.New_call_39
public import X86.Code.Placed

/-!
# Sweep EQ in the program

`multilinear::eq_table` (`Multilinear_eq_table`) by `EqTab.spec`: `eq_table_serial`'s contract (`eqTableSerial`),
libc's allocator (`calloc` and `malloc` succeeding, `free`), `New_call_38`'s (`newCall38`) discharged, given
`dispatch`'s. `multilinear::eq_sums` (`Multilinear_eq_sums`) by `EqSums.spec`: `eq_table`'s (`eqTable`), libc's
`malloc`, `memset` discharged, given `dispatch`'s for allocating families, `New_call_39`'s with the registry's effect
(`EqSums.PostR39`) and the steps not yet proved (`EqSums.Rest`).
-/

namespace X86.Pilot

@[expose] public section

/-- `stable_primitives::multilinear::eq_table(r)`: its contract at its address in the program, `eq_table_serial`'s
and its pool task's discharged, libc's allocator succeeding, given `dispatch`'s contract. -/
theorem eqTable [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    (hd : DispatchKit.DispatchSpec D) :
    Spec (Host.addrOf X86.Code.F.Multilinear_eq_table.offset) (EqTab.Pre D) (EqTab.Post D) :=
  EqTab.spec (X86.Code.F.Multilinear_eq_table.placed h)
    (Spec.at_entry (X86.Code.F.Multilinear_eq_table_serial.placed h) X86.Code.F.Multilinear_eq_table_serial.entry_at
      (eqTableSerial h hlibc))
    hlibc.callocOk hlibc.mallocOk hlibc.free hd
    (Spec.at_entry (X86.Code.F.New_call_38.placed h) X86.Code.F.New_call_38.entry_at (newCall38 h))

/-- `stable_primitives::multilinear::eq_sums(point, columns)`: its contract at its address in the program, `eq_table`'s,
`malloc`'s and `memset`'s discharged, given `dispatch`'s contracts, the pool task's with the registry's effect and the
steps not yet proved. -/
theorem eqSums [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    (hd : DispatchKit.DispatchSpec D) (hda : DispatchAlloc.ADispatchSpec D)
    (h39 : Spec (Host.addrOf X86.Code.F.New_call_39.offset) NC39Model.Pre EqSums.PostR39)
    (hr : EqSums.Rest D X86.Code.F.Multilinear_eq_sums.offset) :
    Spec (Host.addrOf X86.Code.F.Multilinear_eq_sums.offset) (EqSums.Pre D) (EqSums.Post D) :=
  EqSums.spec (X86.Code.F.Multilinear_eq_sums.placed h)
    (Spec.at_entry (X86.Code.F.Multilinear_eq_table.placed h) X86.Code.F.Multilinear_eq_table.entry_at
      (eqTable h hlibc hd))
    hlibc.mallocOk hda (Spec.at_entry (X86.Code.F.New_call_39.placed h) X86.Code.F.New_call_39.entry_at h39)
    (memset h) hr

end

end X86.Pilot

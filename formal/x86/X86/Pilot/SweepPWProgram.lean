module

public import X86.Pilot.Program
public import X86.Pilot.OSWSpec
public import X86.Pilot.SweepEQProgram
public import X86.Code.F.Open_slot_weights
public import X86.Code.F.Multilinear_eq_table
public import X86.Code.F.Field_mul
public import X86.Code.Placed

/-!
# Sweep PW in the program

`keccak_gkr::open::slot_weights` (`Open_slot_weights`) by `OSW.spec`: `eq_table`'s contract (`eqTable`, given
`dispatch`'s), `field::mul`'s (`fieldMul`) and libc's allocator (`calloc` succeeding, `free`) discharged.
-/

namespace X86.Pilot

@[expose] public section

/-- `stable_keccak_gkr::open::slot_weights(shape, claim, first, count)`: its contract at its address in the program,
`eq_table`'s and `field::mul`'s discharged, libc's allocator succeeding, given `dispatch`'s contract. -/
theorem openSlotWeights [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    (hd : DispatchKit.DispatchSpec D) :
    Spec (Host.addrOf X86.Code.F.Open_slot_weights.offset) (OSW.Pre D) (OSW.Post D) :=
  OSW.spec (X86.Code.F.Open_slot_weights.placed h)
    (Spec.at_entry (X86.Code.F.Multilinear_eq_table.placed h) X86.Code.F.Multilinear_eq_table.entry_at
      (eqTable h hlibc hd))
    hlibc.callocOk hlibc.free
    (Spec.at_entry (X86.Code.F.Field_mul.placed h) X86.Code.F.Field_mul.entry_at (fieldMul h))

end

end X86.Pilot

module

public import X86.Pilot.Program
public import X86.Pilot.OSWSpec
public import X86.Pilot.SweepEQProgram
public import X86.Code.F.Open_slot_weights_a7fa06b0
public import X86.Code.F.Multilinear_eq_table_522dbc3e
public import X86.Code.F.Field_mul_34eb0621
public import X86.Code.Placed
public import X86.Pilot.DispatchInline

/-!
# Sweep PW in the program

`keccak_gkr::open::slot_weights` (`Open_slot_weights`) by `OSW.spec`, from its precondition with the single-thread
ambient state (`Amb`): `field::mul`'s (`fieldMul`) and libc's allocator (`calloc` succeeding, `free`) discharged;
`eq_table`'s contract a hypothesis (`hEqTable`: the contract its retired proof stated, over `EqTab.Pre` with `Amb`,
given `dispatch`'s single-thread contract, which is discharged for `144 ≤ D` by `DispatchKit.dispatchSpecI_of`).
-/

namespace X86.Pilot

@[expose] public section

/-- `stable_keccak_gkr::open::slot_weights(shape, claim, first, count)`: its contract at its address in the program,
from `OSW.Pre` with the single-thread ambient state, `field::mul`'s discharged, libc's allocator succeeding, given
`eq_table`'s contract (`hEqTable`). -/
theorem openSlotWeights [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    (hD : 144 ≤ D)
    (hEqTable : ∀ (_ : Alloc.Libc) {D : Nat} (_ : DispatchKit.DispatchSpecI D),
      Spec (Host.addrOf X86.Code.F.Multilinear_eq_table_522dbc3e.offset)
        (fun m => EqTab.Pre D m ∧ Amb (EqTab.Z D (EqTableSerial.nOf m)) m) (EqTab.Post D)) :
    Spec (Host.addrOf X86.Code.F.Open_slot_weights_a7fa06b0.offset)
      (fun m => OSW.Pre D m ∧ Amb (AllocModel.stack + OSW.fr D) m) (OSW.Post D) :=
  OSW.spec (X86.Code.F.Open_slot_weights_a7fa06b0.placed h) hlibc.fsKept
    (Spec.at_entry (X86.Code.F.Multilinear_eq_table_522dbc3e.placed h) X86.Code.F.Multilinear_eq_table_522dbc3e.entry_at
      (hEqTable hlibc (DispatchKit.dispatchSpecI_of h hlibc hD)))
    hlibc.callocOk hlibc.free
    (Spec.at_entry (X86.Code.F.Field_mul_34eb0621.placed h) X86.Code.F.Field_mul_34eb0621.entry_at (fieldMul h))

end

end X86.Pilot

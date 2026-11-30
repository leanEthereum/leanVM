module

public import X86.Pilot.SweepNC6TWPProgram
public import X86.Pilot.TWPCAdapt

/-!
# `write_pairs` with its task's semantics `pair_values`'

`tableWritePairs'` over `TWPC.X`: chunk `i`'s values and rows are `pair_values`' at the call `New_call_6` makes for
it (`TWPC.c0 m i`), `NC6TWP.Adapt` discharged by `TWPC.adapt`.
-/

namespace X86.Pilot

@[expose] public section

/-- **`stable_keccak_gkr::table::write_pairs`**: its contract at its address in the program, libc's allocator
succeeding, given `dispatch`'s contract; result word `j` is `red64` of the XOR over the chunks of `pair_values`'
words `2 j` and `2 j + 1` (`TWPC.X`, `TWPC.val_eq`), every chunk's rows as `pair_values` writes them. -/
theorem tableWritePairsC [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    (hd : DispatchKit.DispatchSpec D) :
    Spec (Host.addrOf X86.Code.F.Table_write_pairs.offset) (TWP.Pre D TWPC.X) (TWP.Post D TWPC.X) :=
  tableWritePairs' h hlibc hd (TWPC.adapt D)

end

end X86.Pilot

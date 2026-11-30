module

public import X86.Pilot.LayoutOfTPre
public import X86.Code.F.Layout_layout_of
public import X86.Code
public import X86.Code.Placed
import X86.Pilot.LayoutOfMidParts
import X86.Pilot.SweepRegVProgram
import X86.Pilot.SweepZProgram
import X86.Pilot.GrowNNProgram
import X86.Code.F.Grow_one_18
import X86.Code.F.Layout_table_blocks
import X86.Code.F.Padding
import X86.Code.F.From_iter_3
import X86.Code.F.Rustc_rust_alloc

/-!
# `cpu::layout::layout_of`: each table's turn in the program

`layoutOfTurn`: `LayoutOf.TurnOkT` at `layout_of`'s address, the callees discharged (`Table::padding`, `memcpy`,
`from_iter`, `grow_one`, `__rust_alloc`, `table_blocks` with trees of depth at most 8, libc's `malloc` and `free`).
The turn's modules are imported privately, so an edit to them rebuilds this module alone.
-/

namespace X86.Pilot

@[expose] public section

/-- **Each table's turn** of `cpu::layout::layout_of` in the program, under the turn's precondition. -/
theorem layoutOfTurn [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    LayoutOf.TurnOkT X86.Code.F.Layout_layout_of.offset :=
  LayoutOf.turnOkT (X86.Code.F.Layout_layout_of.placed h)
    (Spec.at_entry (X86.Code.F.Padding.placed h) X86.Code.F.Padding.entry_at (tablePaddingV h hlibc))
    (memcpy h)
    (Spec.at_entry (X86.Code.F.From_iter_3.placed h) X86.Code.F.From_iter_3.entry_at (fromIterCoordV h hlibc))
    (Spec.at_entry (X86.Code.F.Grow_one_18.placed h) X86.Code.F.Grow_one_18.entry_at (GrowNN.growOne_18 h hlibc))
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (rustAllocNN h hlibc))
    hlibc.mallocOk
    (Spec.at_entry (X86.Code.F.Layout_table_blocks.placed h) X86.Code.F.Layout_table_blocks.entry_at
      (tableBlocks h hlibc 8))
    hlibc.free

end

end X86.Pilot

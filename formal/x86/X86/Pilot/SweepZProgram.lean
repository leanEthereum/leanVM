module

public import X86.Pilot.Program
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.TableBlocks

/-!
# Sweep Z in the program

`cpu::layout::table_blocks` (`Layout_table_blocks`) by `TableBlocks.spec`: `__rust_alloc` (`GrowNN.rustAlloc`, nonnull),
`leaf::coord_at` (`leafCoordAt`) and `RawVec<Block>::grow_one` (`Grow_one_16`, `GrowNN.growOne_15`) discharged, libc's
allocator as `Alloc.Libc`.
-/

namespace X86.Pilot

@[expose] public section

/-- `cpu::layout::table_blocks`: its contract at its address in the program. -/
theorem tableBlocks [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) (D : Nat) :
    Spec (Host.addrOf X86.Code.F.Layout_table_blocks_c7ee1e7c.offset) (TableBlocks.Pre D) (TableBlocks.PostC D) :=
  TableBlocks.spec (X86.Code.F.Layout_table_blocks_c7ee1e7c.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (GrowNN.rustAlloc h hlibc))
    (Spec.at_entry (X86.Code.F.Leaf_coord_at_a248cf66.placed h) X86.Code.F.Leaf_coord_at_a248cf66.entry_at (leafCoordAt h))
    (Spec.at_entry (X86.Code.F.Grow_one_a401a984.placed h) X86.Code.F.Grow_one_a401a984.entry_at (GrowNN.growOne_15 h hlibc))
    hlibc.free

end

end X86.Pilot

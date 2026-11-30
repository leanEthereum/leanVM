module

public import X86.Pilot.SweepLO5Program
public import X86.Pilot.LayoutOfTurnProg

/-!
# Sweep LO6 in the program

`cpu::layout::layout_of` at its address in the program, every part discharged: the entry by `boundary_blocks`'
contract, each table's turn by `layoutOfTurn`, `col_kappas` and the rest as in `layoutOfOfParts3`. Under `Pre` and
the turn's precondition `TPre` (`KECCAK`'s flush array below `2^32`, the static flushes' coordinates valid for
`coord_at` on their table's row).
-/

namespace X86.Pilot

@[expose] public section

/-- **`cpu::layout::layout_of`**: its contract at its address in the program, under `Pre` and `TPre`. -/
theorem layoutOf [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Layout_layout_of.offset) (fun m => LayoutOf.Pre m ∧ LayoutOf.TPre m)
      LayoutOf.Post :=
  LayoutOf.spec_ofT
    (LayoutOf.entryOk (X86.Code.F.Layout_layout_of.placed h)
      (Spec.at_entry (X86.Code.F.Layout_boundary_blocks.placed h) X86.Code.F.Layout_boundary_blocks.entry_at
        (layoutBoundaryBlocksB h hlibc)))
    (layoutOfTurn h hlibc)
    (LayoutOf.kappaOk' (X86.Code.F.Layout_layout_of.placed h)
      (Spec.at_entry (X86.Code.F.Layout_col_kappa_sources.placed h) X86.Code.F.Layout_col_kappa_sources.entry_at
        (layoutColKappaSources h hlibc))
      (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
        (GrowNN.rustAlloc h hlibc))
      hlibc.free)
    (LayoutOf.finOk' (X86.Code.F.Layout_layout_of.placed h)
      (Spec.at_entry (X86.Code.F.Grow_one_23.placed h) X86.Code.F.Grow_one_23.entry_at (GrowNN.growOne_24 h hlibc))
      (Spec.at_entry (X86.Code.F.Multilinear_stack_offsets.placed h) X86.Code.F.Multilinear_stack_offsets.entry_at
        (multilinearStackOffsets h hlibc))
      (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
        (GrowNN.rustAlloc h hlibc))
      hlibc.free)

end

end X86.Pilot

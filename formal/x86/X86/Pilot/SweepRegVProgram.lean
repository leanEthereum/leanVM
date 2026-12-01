module

public import X86.Pilot.Program
public import X86.Pilot.SweepMProgram
public import X86.Pilot.FromElemF64LvProgram
public import X86.Pilot.RegVPad
public import X86.Pilot.RegVFI3
public import X86.Pilot.RegVCoord
public import X86.Pilot.LayoutOfTurnDefs
public import X86.Pilot.LayoutOfTurnFI
public import X86.Code.F.Padding_979ccbd7
public import X86.Code.F.From_iter_1798d114
public import X86.Code.F.Coord_83ad8409
public import X86.Code.F.From_elem_3d89b9f5
public import X86.Code.F.Keccak256_keccak_f_eceb2b89
public import X86.Code.F.Rustc_rust_alloc_f38707ec
public import X86.Code.Placed

/-!
# Contracts with the registry kept, in the program

`tables::C::coord` (`Coord`) by `Coord.specV`, `Vec<Coord>::from_iter` (`From_iter_3`) by `FI3.specV` and
`Table::padding` (`Padding`) by `Padding.specV` (with `from_elem`'s `PostLv`): each keeps every registry entry at a
byte of the entry's data memory, but `padding`'s result buffer. The last two in the forms `layout_of`'s turn takes
(`LayoutOf.FI3PostS`, `LayoutOf.PadPostS`), libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `tables::C::coord`, recursive: `coord` with every registry entry at a data byte kept, libc's allocator
succeeding. -/
theorem coordV [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Coord_83ad8409.offset) Coord.Pre Coord.PostV :=
  Coord.specV (X86.Code.F.Coord_83ad8409.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (rustAllocNN h hlibc))

/-- `Vec<leaf::Coord>::from_iter` over `cs.iter().map(|c| c.coord(*base))`: `fromIterCoord` with every registry
entry at a data byte kept (`LayoutOf.FI3PostS`), libc's allocator succeeding. -/
theorem fromIterCoordV [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.From_iter_1798d114.offset) FI3.Pre LayoutOf.FI3PostS :=
  FI3.specV (X86.Code.F.From_iter_1798d114.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (rustAllocNN h hlibc))
    (Spec.at_entry (X86.Code.F.Coord_83ad8409.placed h) X86.Code.F.Coord_83ad8409.entry_at (coordV h hlibc))

/-- `tables::Table::padding`: `tablePadding` with every registry entry at a data byte kept but the result buffer's
(`LayoutOf.PadPostS`), libc's allocator succeeding. -/
theorem tablePaddingV [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Padding_979ccbd7.offset) Padding.Pre LayoutOf.PadPostS :=
  Padding.specV (X86.Code.F.Padding_979ccbd7.placed h)
    (Spec.at_entry (X86.Code.F.From_elem_3d89b9f5.placed h) X86.Code.F.From_elem_3d89b9f5.entry_at (fromElemF64Lv h hlibc))
    (Spec.at_entry (X86.Code.F.Keccak256_keccak_f_eceb2b89.placed h) X86.Code.F.Keccak256_keccak_f_eceb2b89.entry_at
      (keccak256KeccakF h))
    (memcpy h)

end

end X86.Pilot

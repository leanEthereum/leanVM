module

public import X86.Pilot.GrowNNProgram
public import X86.Pilot.GrowNNReserveH8

/-!
# `do_reserve_and_handle` for 16-byte elements (`stable_primitives`' copy) in the program

`Reserve_do_reserve_and_handle_8ac1bc1c`: `GrowNN.reserveHandle_2`'s contract, `finish_grow` for 16-byte elements
(`GrowNN.finishGrow3`) discharged, libc's `malloc` and `realloc` succeeding.
-/

namespace X86.Pilot.GrowNN

@[expose] public section

/-- `RawVecInner::reserve::do_reserve_and_handle` for 16-byte elements aligned to 8 (`multilinear::fold`'s): returns,
`len + additional` not overflowing and the new layout valid. -/
theorem reserveHandle_8 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Reserve_do_reserve_and_handle_8ac1bc1c.offset) GrowNNReserveH.PreR
      (GrowNNInline.Post 16 8 GrowNNReserveH.nc) :=
  GrowNNReserveH8.spec (X86.Code.F.Reserve_do_reserve_and_handle_8ac1bc1c.placed h)
    (Spec.at_entry (X86.Code.F.Finish_grow_52237265.placed h) X86.Code.F.Finish_grow_52237265.entry_at
      (GrowNN.finishGrow3 h hlibc))

end

end X86.Pilot.GrowNN

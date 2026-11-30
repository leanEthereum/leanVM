module

public import X86.Code.Placed
public import X86.Pilot.Dlog
public import X86.Pilot.RustAllocNN

/-!
# `GPow::dlog` in the program

Its contract at its address, `get_or_insert`'s (nonnull table), `slot`'s, `__rust_alloc`'s, `F64::inv`'s and `get`'s
discharged; libc's `malloc` (nonnull), `posix_memalign` (succeeding) and `free` assumed, as in `Program.lean`.
-/

namespace X86.Pilot.SweepDlogProgram

open X86.Pilot

@[expose] public section

/-- `stable_lean_vm_core::cpu::hints::GPow::dlog`, baby-step giant-step: its contract at its address in the program. -/
theorem dlog [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Dlog.offset) Dlog.Pre Dlog.Post := by
  have hsl := Spec.at_entry (X86.Code.F.Slot.placed h) X86.Code.F.Slot.entry_at
    (WordMapSlot.spec (X86.Code.F.Slot.placed h))
  have hra := Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
    (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc.placed h) hlibc.mallocOk hlibc.posixMemalignOk)
  have hgoi := Spec.at_entry (X86.Code.F.Get_or_insert.placed h) X86.Code.F.Get_or_insert.entry_at
    (GetOrInsert.specNz (X86.Code.F.Get_or_insert.placed h) hsl hra hlibc.free)
  have hinv := Spec.at_entry (X86.Code.F.Inv.placed h) X86.Code.F.Inv.entry_at (F64Inv.spec (X86.Code.F.Inv.placed h))
  have hget := Spec.at_entry (X86.Code.F.Get.placed h) X86.Code.F.Get.entry_at
    (WordMapGet.spec (X86.Code.F.Get.placed h) hsl)
  exact Dlog.spec (X86.Code.F.Dlog.placed h) hgoi hinv hlibc.mallocOk hget

end

end X86.Pilot.SweepDlogProgram

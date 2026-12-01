module

public import X86.Pilot.SweepHint4Program
public import X86.Pilot.Put
public import X86.Pilot.Program
public import X86.Pilot.GrowNNProgram

/-!
# Sweep Hint 5 in the program

`cpu::execute::Mem::put` (`Put`) by `Put.spec`: `Mem::store` with the count kept (`memStoreX`), `WordMap::get`
(`wordMapGet`), `RawVec::grow_one` for `u32`s (`GrowNN.growOne_10`), libc's `malloc` and `free`, the allocator
succeeding. `putSpec_of`: `ExecScalarsMemSpec.PutSpec` from it, given the two facts its precondition leaves to the
caller (the stack aligned, the `Mem`'s blocks apart from its header).
-/

namespace X86.Pilot

open X86.Pilot.ExecScalarsMemSpec

@[expose] public section

/-- **`cpu::execute::Mem::put`**: its contract at its address in the program. -/
theorem memPut [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Put_b99e3a94.offset) Put.Pre Put.Post :=
  Put.spec (X86.Code.F.Put_b99e3a94.placed h)
    (Spec.at_entry (X86.Code.F.Store_57b0a0e0.placed h) X86.Code.F.Store_57b0a0e0.entry_at (memStoreX h hlibc))
    hlibc.mallocOk
    (Spec.at_entry (X86.Code.F.Get_19ec259b.placed h) X86.Code.F.Get_19ec259b.entry_at (wordMapGet h))
    (Spec.at_entry (X86.Code.F.Grow_one_6984a4ee.placed h) X86.Code.F.Grow_one_6984a4ee.entry_at (GrowNN.growOne_10 h hlibc))
    hlibc.free

/-- **`ExecScalarsMemSpec.PutSpec`** from `memPut`, given at each call the stack aligned and the `Mem`'s blocks apart
from its 144-byte header. -/
theorem putSpec_of [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hal : ∀ m, PutPre m → (rspOf m).toNat % 16 = 8)
    (hhdr : ∀ m, PutPre m → ∀ b ∈ ExecScalarsDec.memBlocks m.dmem (reg m .rdi), b.2 ≠ 0 →
      Apart b.1 b.2 (reg m .rdi) 144) : PutSpec :=
  Spec.at_entry (X86.Code.F.Put_b99e3a94.placed h) X86.Code.F.Put_b99e3a94.entry_at fun m hm =>
    memPut h hlibc m ⟨hm.1, hal m hm, hm.2.1, hhdr m hm, hm.2.2⟩

end

end X86.Pilot

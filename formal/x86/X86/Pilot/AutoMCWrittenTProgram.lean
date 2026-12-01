module

public import X86.Auto.MCWritten
public import X86.Pilot.Program
public import X86.Pilot.RustAllocNN
public import X86.Code.Placed

/-!
# `Stable_parallel_map_collect_a6707c6e` in the program over its task's contract (X86/Auto generic wrapper)

`X86.Auto.MCWritten.specT` at its address, over the task's own contract: the task's program theorem `writtenTask`; the
precondition `MCPreT` (`MCPreI` and the caller's `TaskOk`) over `WrittenTask.Pre` and `WrittenTask.Post`; no other
hypothesis.
-/

namespace X86.Pilot

@[expose] public section

open X86.Auto X86.Auto.MCWritten in
/-- **`map_collect` (`a6707c6e`) on one thread**, its task's contract `WrittenTask.Pre`/`WrittenTask.Post`. -/
theorem mapCollectWrittenT [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {D S : Nat} (hD : 144 ≤ D) {ro : MachineData → List (BitVec 64 × Nat)}
    {R : MachineData → Nat → DataMem → BitVec 64 → Prop}
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < 32768, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      R m i d a → R m i d' a) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_map_collect_a6707c6e.offset)
      (MCPreT W S 32768 8 task ro WrittenTask.Pre WrittenTask.Post R D) (MCPostL 32768 8 48 (D + S) R) :=
  specT (X86.Code.F.Stable_parallel_map_collect_a6707c6e.placed h) hlibc.fsKept
    (DispatchKit.dispatchSpecI_of h hlibc hD)
    (Spec.at_entry (X86.Code.F.New_call_9b5348ec.placed h) X86.Code.F.New_call_9b5348ec.entry_at
      (writtenTask h)) hR
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h)
      X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) hlibc.mallocOk hlibc.posixMemalignOk))

end

end X86.Pilot

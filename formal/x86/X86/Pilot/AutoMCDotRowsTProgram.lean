module

public import X86.Auto.MCDotRows
public import X86.Pilot.Program
public import X86.Pilot.RustAllocNN
public import X86.Code.Placed

/-!
# `Stable_parallel_map_collect_079eed4b` in the program over its task's contract (X86/Auto generic wrapper)

`X86.Auto.MCDotRows.specT` at its address, over the task's own contract: the task's program theorem `dotRowsTask`; the
precondition `MCPreT` (`MCPreI` and the caller's `TaskOk`) over `DotRowsTask.Pre` and `DotRowsTask.Post`; no other
hypothesis.
-/

namespace X86.Pilot

@[expose] public section

open X86.Auto X86.Auto.MCDotRows in
/-- **`map_collect` (`079eed4b`) on one thread**, its task's contract `DotRowsTask.Pre`/`DotRowsTask.Post`. -/
theorem mapCollectDotRowsT [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {D S : Nat} (hD : 144 ≤ D) {ro : MachineData → List (BitVec 64 × Nat)}
    {R : MachineData → Nat → DataMem → BitVec 64 → Prop}
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < 16, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      R m i d a → R m i d' a) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_map_collect_079eed4b.offset)
      (MCPreT W S 16 32 task ro DotRowsTask.Pre DotRowsTask.Post R D) (MCPostL 16 8 80 (D + S) R) :=
  specT (X86.Code.F.Stable_parallel_map_collect_079eed4b.placed h) hlibc.fsKept
    (DispatchKit.dispatchSpecI_of h hlibc hD)
    (Spec.at_entry (X86.Code.F.New_call_69122d05.placed h) X86.Code.F.New_call_69122d05.entry_at
      (dotRowsTask h)) hR
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h)
      X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) hlibc.mallocOk hlibc.posixMemalignOk))

end

end X86.Pilot

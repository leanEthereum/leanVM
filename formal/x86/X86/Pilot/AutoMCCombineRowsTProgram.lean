module

public import X86.Auto.MCCombineRows
public import X86.Pilot.SweepFProgram
public import X86.Pilot.RustAllocNN
public import X86.Code.Placed

/-!
# `Stable_parallel_map_collect_138e5dae` in the program over its task's contract (X86/Auto generic wrapper)

`X86.Auto.MCCombineRows.specT` at its address, over the task's own contract: the task's program theorem
`combineRowsTask (hlibc := hlibc)`; the precondition `MCPreT` (`MCPreI` and the caller's `TaskOk`) over
`NC15Model.Pre` and `NC15Model.Post`; no other hypothesis.
-/

namespace X86.Pilot

@[expose] public section

open X86.Auto X86.Auto.MCCombineRows in
/-- **`map_collect` (`138e5dae`) on one thread**, its task's contract `NC15Model.Pre`/`NC15Model.Post`. -/
theorem mapCollectCombineRowsT [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {D S : Nat} (hD : 144 ≤ D) {ro : MachineData → List (BitVec 64 × Nat)}
    {R : MachineData → Nat → DataMem → BitVec 64 → Prop}
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < 24, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      R m i d a → R m i d' a) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_map_collect_138e5dae.offset)
      (MCPreT W S 24 32 task ro NC15Model.Pre NC15Model.Post R D) (MCPostL 24 8 80 (D + S) R) :=
  specT (X86.Code.F.Stable_parallel_map_collect_138e5dae.placed h) hlibc.fsKept
    (DispatchKit.dispatchSpecI_of h hlibc hD)
    (Spec.at_entry (X86.Code.F.New_call_28e09140.placed h) X86.Code.F.New_call_28e09140.entry_at
      (combineRowsTask (hlibc := hlibc) h)) hR
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h)
      X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) hlibc.mallocOk hlibc.posixMemalignOk))

end

end X86.Pilot

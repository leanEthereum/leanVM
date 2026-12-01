module

public import X86.Auto.MCEqSumsT
public import X86.Pilot.SweepN39Program
public import X86.Code.Placed

/-!
# `Stable_parallel_map_collect_b5051642` in the program over its task's contract (X86/Auto generic wrapper)

`X86.Auto.MCEqSumsT.specT` at its address, over the task's own contract: the task's program theorem
`eqSumsTask (hlibc := hlibc)`; the precondition `MCPreT` (`MCPreI` and the caller's `TaskOk`) over
`NC39Model.Pre` and `NC39Model.Post`; no other hypothesis.
-/

namespace X86.Pilot

@[expose] public section

open X86.Auto X86.Auto.MCEqSumsT in
/-- **`map_collect` (`b5051642`) on one thread**, its task's contract `NC39Model.Pre`/`NC39Model.Post`. -/
theorem mapCollectEqSumsTT [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {D S : Nat} (hD : 144 ≤ D) {ro : MachineData → List (BitVec 64 × Nat)}
    {R : MachineData → Nat → DataMem → BitVec 64 → Prop}
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < 24, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      R m i d a → R m i d' a) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_map_collect_b5051642.offset)
      (MCPreT W S 24 32 task ro NC39Model.Pre NC39Model.Post R D) (MCPostL 24 8 80 (D + S) R) :=
  specT (X86.Code.F.Stable_parallel_map_collect_b5051642.placed h) hlibc.fsKept
    (DispatchKit.dispatchSpecI_of h hlibc hD)
    (Spec.at_entry (X86.Code.F.New_call_08289a04.placed h) X86.Code.F.New_call_08289a04.entry_at
      (eqSumsTask (hlibc := hlibc) h)) hR
    hlibc.mallocOk

end

end X86.Pilot

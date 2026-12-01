module

public import X86.Auto.MCSkipSums
public import X86.Pilot.SweepNC4Program
public import X86.Code.Placed

/-!
# `Stable_parallel_map_collect_3a8ce62e` in the program over its task's contract (X86/Auto generic wrapper)

`X86.Auto.MCSkipSums.specT` at its address, over the task's own contract: the task's program theorem
`skipSumsTask`; the precondition `MCPreT` (`MCPreI` and the caller's `TaskOk`) over
`(fun m => NC4Model.Pre m ∧ NC4BodyStage3.BPF m)` and `(NC4Model.Post NC4BodyModel6.cF)`; no other hypothesis.
-/

namespace X86.Pilot

@[expose] public section

open X86.Auto X86.Auto.MCSkipSums in
/-- **`map_collect` (`3a8ce62e`) on one thread**, its task's contract (`NC4Model.Pre` and `NC4BodyStage3.BPF`,
`NC4Model.Post`). -/
theorem mapCollectSkipSumsT [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {D S : Nat} (hD : 144 ≤ D) {ro : MachineData → List (BitVec 64 × Nat)}
    {R : MachineData → Nat → DataMem → BitVec 64 → Prop}
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < 5184, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      R m i d a → R m i d' a) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_map_collect_3a8ce62e.offset)
      (MCPreT W S 5184 32 task ro (fun m => NC4Model.Pre m ∧ NC4BodyStage3.BPF m) (NC4Model.Post NC4BodyModel6.cF) R
        D) (MCPostL 5184 16 80 (D + S) R) :=
  specT (X86.Code.F.Stable_parallel_map_collect_3a8ce62e.placed h) hlibc.fsKept
    (DispatchKit.dispatchSpecI_of h hlibc hD)
    (Spec.at_entry (X86.Code.F.New_call_abe710e4.placed h) X86.Code.F.New_call_abe710e4.entry_at
      (skipSumsTask h)) hR
    hlibc.mallocOk

end

end X86.Pilot

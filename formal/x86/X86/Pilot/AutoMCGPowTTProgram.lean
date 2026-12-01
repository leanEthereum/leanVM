module

public import X86.Auto.MCGPowT
public import X86.Pilot.Tab11ImgProgram
public import X86.Code.Placed

/-!
# `Stable_parallel_map_collect_b9b798d7` in the program over its task's contract (X86/Auto generic wrapper)

`X86.Auto.MCGPowT.specT` at its address, over the task's own contract: the task's program theorem
`X86.Pilot.GPowersTask.gPowersTaskImg`; the precondition `MCPreT` (`MCPreI` and the caller's `TaskOk`) over
`GPowersTask.PreImg` and `GPowersTask.Post`; no other hypothesis.
-/

namespace X86.Pilot

@[expose] public section

open X86.Auto X86.Auto.MCGPowT in
/-- **`map_collect` (`b9b798d7`) on one thread**, its task's contract `GPowersTask.PreImg`/`GPowersTask.Post`. -/
theorem mapCollectGPowTT [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {D S : Nat} (hD : 144 ≤ D) {ro : MachineData → List (BitVec 64 × Nat)}
    {R : MachineData → Nat → DataMem → BitVec 64 → Prop}
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < 8, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      R m i d a → R m i d' a) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_map_collect_b9b798d7.offset)
      (MCPreT W S 8 0 task ro GPowersTask.PreImg GPowersTask.Post R D) (MCPostL 8 8 32 (D + S) R) :=
  specT (X86.Code.F.Stable_parallel_map_collect_b9b798d7.placed h) hlibc.fsKept
    (DispatchKit.dispatchSpecI_of h hlibc hD)
    (Spec.at_entry (X86.Code.F.New_call_390ccfe5.placed h) X86.Code.F.New_call_390ccfe5.entry_at
      (X86.Pilot.GPowersTask.gPowersTaskImg h)) hR
    hlibc.mallocOk

end

end X86.Pilot

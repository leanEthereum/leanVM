module

public import X86.Auto.MCExpand
public import X86.Pilot.Tab11ImgProgram
public import X86.Code.Placed

/-!
# `Stable_parallel_map_collect_78379a6d` in the program over its task's contract (X86/Auto generic wrapper)

`X86.Auto.MCExpand.specT` at its address, over the task's own contract: the task's program theorem
`ExpandModel.expandTaskImg`; the precondition `MCPreT` (`MCPreI` and the caller's `TaskOk`) over `ExpandModel.PreImg`
and `ExpandModel.Post`; no other hypothesis.
-/

namespace X86.Pilot

@[expose] public section

open X86.Auto X86.Auto.MCExpand in
/-- **`map_collect` (`78379a6d`) on one thread**, its task's contract `ExpandModel.PreImg`/`ExpandModel.Post`. -/
theorem mapCollectExpandT [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {D S : Nat} (hD : 144 ≤ D) {ro : MachineData → List (BitVec 64 × Nat)}
    {R : MachineData → Nat → DataMem → BitVec 64 → Prop}
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < 128, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      R m i d a → R m i d' a) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_map_collect_78379a6d.offset)
      (MCPreT W S 128 40 task ro ExpandModel.PreImg ExpandModel.Post R D) (MCPostL 128 32 80 (D + S) R) :=
  specT (X86.Code.F.Stable_parallel_map_collect_78379a6d.placed h) hlibc.fsKept
    (DispatchKit.dispatchSpecI_of h hlibc hD)
    (Spec.at_entry (X86.Code.F.New_call_50580ca7.placed h) X86.Code.F.New_call_50580ca7.entry_at
      (ExpandModel.expandTaskImg h)) hR
    hlibc.posixMemalignOk

end

end X86.Pilot

module

public import X86.Auto.MCFindFirstT
public import X86.Pilot.Tab7ImgProgram
public import X86.Pilot.RustAllocNN
public import X86.Code.Placed

/-!
# `Stable_parallel_map_collect_0e1715cd` in the program over its task's contract (X86/Auto generic wrapper)

`X86.Auto.MCFindFirstT.specT` at its address, over the task's own contract: the task's program theorem
`X86.Pilot.GrindTask.grindTaskImg (hal := hal)`; the precondition `MCPreT` (`MCPreI` and the caller's `TaskOk`) over
`GrindTask.PreImg` and `GrindTask.Post`; no other hypothesis but the hypotheses stated.
-/

namespace X86.Pilot

@[expose] public section

open X86.Auto X86.Auto.MCFindFirstT in
/-- **`map_collect` (`0e1715cd`) on one thread**, its task's contract `GrindTask.PreImg`/`GrindTask.Post`. -/
theorem mapCollectFindFirstTT [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hal : ImageFacts2.Aligned)
    {D S : Nat} (hD : 144 ≤ D) {ro : MachineData → List (BitVec 64 × Nat)}
    {R : MachineData → Nat → DataMem → BitVec 64 → Prop}
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < 16, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      R m i d a → R m i d' a) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_map_collect_0e1715cd.offset)
      (MCPreT W S 16 32 task ro GrindTask.PreImg GrindTask.Post R D) (MCPostL 16 8 80 (D + S) R) :=
  specT (X86.Code.F.Stable_parallel_map_collect_0e1715cd.placed h) hlibc.fsKept
    (DispatchKit.dispatchSpecI_of h hlibc hD)
    (Spec.at_entry (X86.Code.F.New_call_6d209e4f.placed h) X86.Code.F.New_call_6d209e4f.entry_at
      (X86.Pilot.GrindTask.grindTaskImg (hal := hal) h)) hR
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h)
      X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) hlibc.mallocOk hlibc.posixMemalignOk))

end

end X86.Pilot

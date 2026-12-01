module

public import X86.Auto.MCBuildLeaves
public import X86.Pilot.SweepRProgram
public import X86.Pilot.RustAllocNN
public import X86.Code.Placed

/-!
# `Stable_parallel_map_collect_9cd10d81` in the program over its task's contract (X86/Auto generic wrapper)

`X86.Auto.MCBuildLeaves.specT` at its address, over the task's own contract: the task's program theorem
`buildLeavesTask`; the precondition `MCPreT` (`MCPreI` and the caller's `TaskOk`) over `NC18Model.Pre` and
`NC18Model.Post`; no other hypothesis.
-/

namespace X86.Pilot

@[expose] public section

open X86.Auto X86.Auto.MCBuildLeaves in
/-- **`map_collect` (`9cd10d81`) on one thread**, its task's contract `NC18Model.Pre`/`NC18Model.Post`. -/
theorem mapCollectBuildLeavesT [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {D S : Nat} (hD : 144 ≤ D) {ro : MachineData → List (BitVec 64 × Nat)}
    {R : MachineData → Nat → DataMem → BitVec 64 → Prop}
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < 128, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      R m i d a → R m i d' a) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_map_collect_9cd10d81.offset)
      (MCPreT W S 128 32 task ro NC18Model.Pre NC18Model.Post R D) (MCPostL 128 8 80 (D + S) R) :=
  specT (X86.Code.F.Stable_parallel_map_collect_9cd10d81.placed h) hlibc.fsKept
    (DispatchKit.dispatchSpecI_of h hlibc hD)
    (Spec.at_entry (X86.Code.F.New_call_d408634f.placed h) X86.Code.F.New_call_d408634f.entry_at
      (buildLeavesTask h)) hR
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h)
      X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) hlibc.mallocOk hlibc.posixMemalignOk))

end

end X86.Pilot

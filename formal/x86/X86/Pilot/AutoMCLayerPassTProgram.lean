module

public import X86.Auto.MCLayerPass
public import X86.Pilot.Program
public import X86.Pilot.RustAllocNN
public import X86.Code.Placed

/-!
# `Stable_parallel_map_collect_59656d49` in the program over its task's contract (X86/Auto generic wrapper)

`X86.Auto.MCLayerPass.specT` at its address, over the task's own contract: the task's program theorem
`X86.Pilot.layerPassTask`; the precondition `MCPreT` (`MCPreI` and the caller's `TaskOk`) over
`NC13SpecY.PreY` and `NC13Model.Post`; no other hypothesis.
-/

namespace X86.Pilot

@[expose] public section

open X86.Auto X86.Auto.MCLayerPass in
/-- **`map_collect` (`59656d49`) on one thread**, its task's contract `NC13SpecY.PreY`/`NC13Model.Post`. -/
theorem mapCollectLayerPassT [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {D S : Nat} (hD : 144 ≤ D) {ro : MachineData → List (BitVec 64 × Nat)}
    {R : MachineData → Nat → DataMem → BitVec 64 → Prop}
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < 192, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      R m i d a → R m i d' a) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_map_collect_59656d49.offset)
      (MCPreT W S 192 32 task ro NC13SpecY.PreY NC13Model.Post R D) (MCPostL 192 8 80 (D + S) R) :=
  specT (X86.Code.F.Stable_parallel_map_collect_59656d49.placed h) hlibc.fsKept
    (DispatchKit.dispatchSpecI_of h hlibc hD)
    (Spec.at_entry (X86.Code.F.New_call_48a0ed0b.placed h) X86.Code.F.New_call_48a0ed0b.entry_at
      (X86.Pilot.layerPassTask h)) hR
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h)
      X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) hlibc.mallocOk hlibc.posixMemalignOk))

end

end X86.Pilot

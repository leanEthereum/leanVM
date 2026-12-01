module

public import X86.Auto.MCClaimBlocks
public import X86.Pilot.NC36RgProgram
public import X86.Pilot.RustAllocNN
public import X86.Code.Placed

/-!
# `Stable_parallel_map_collect_56cdfecb` in the program over its task's contract (X86/Auto generic wrapper)

`X86.Auto.MCClaimBlocks.specT` at its address, over the task's own contract: the task's program theorem `newCall36Rg
(hlibc := hlibc)`; the precondition `MCPreT` (`MCPreI` and the caller's `TaskOk`) over `NC36Model.Pre` and
`NC36Model.PostRg`; no other hypothesis.
-/

namespace X86.Pilot

@[expose] public section

open X86.Auto X86.Auto.MCClaimBlocks in
/-- **`map_collect` (`56cdfecb`) on one thread**, its task's contract `NC36Model.Pre`/`NC36Model.PostRg`. -/
theorem mapCollectClaimBlocksT [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {D S : Nat} (hD : 144 ≤ D) {ro : MachineData → List (BitVec 64 × Nat)}
    {R : MachineData → Nat → DataMem → BitVec 64 → Prop}
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < 40, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      R m i d a → R m i d' a) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_map_collect_56cdfecb.offset)
      (MCPreT W S 40 32 task ro NC36Model.Pre NC36Model.PostRg R D) (MCPostL 40 8 80 (D + S) R) :=
  specT (X86.Code.F.Stable_parallel_map_collect_56cdfecb.placed h) hlibc.fsKept
    (DispatchKit.dispatchSpecI_of h hlibc hD)
    (Spec.at_entry (X86.Code.F.New_call_260288c3.placed h) X86.Code.F.New_call_260288c3.entry_at
      (newCall36Rg (hlibc := hlibc) h)) hR
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h)
      X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) hlibc.mallocOk hlibc.posixMemalignOk))

end

end X86.Pilot

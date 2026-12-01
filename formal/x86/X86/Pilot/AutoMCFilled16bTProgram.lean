module

public import X86.Auto.MCFilled16b
public import X86.Pilot.Program
public import X86.Code.Placed

/-!
# `Stable_parallel_map_collect_41a76fa9` in the program over its task's contract (X86/Auto generic wrapper)

`X86.Auto.MCFilled16b.specT` at its address, over the task's own contract: the task's program theorem `filled16bTask`;
the precondition `MCPreT` (`MCPreI` and the caller's `TaskOk`) over `Filled16b.Pre` and `Filled16b.Post`; no other
hypothesis.
-/

namespace X86.Pilot

@[expose] public section

open X86.Auto X86.Auto.MCFilled16b in
/-- **`map_collect` (`41a76fa9`) on one thread**, its task's contract `Filled16b.Pre`/`Filled16b.Post`. -/
theorem mapCollectFilled16bT [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {D S : Nat} (hD : 144 ≤ D) {ro : MachineData → List (BitVec 64 × Nat)}
    {R : MachineData → Nat → DataMem → BitVec 64 → Prop}
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < 16, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      R m i d a → R m i d' a) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_map_collect_41a76fa9.offset)
      (MCPreT W S 16 8 task ro Filled16b.Pre Filled16b.Post R D) (MCPostL 16 8 48 (D + S) R) :=
  specT (X86.Code.F.Stable_parallel_map_collect_41a76fa9.placed h) hlibc.fsKept
    (DispatchKit.dispatchSpecI_of h hlibc hD)
    (Spec.at_entry (X86.Code.F.New_call_bc1a32db.placed h) X86.Code.F.New_call_bc1a32db.entry_at
      (filled16bTask h)) hR
    hlibc.mallocOk

end

end X86.Pilot

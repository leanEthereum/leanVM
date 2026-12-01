module

public import X86.Auto.MCFilled
public import X86.Pilot.Program
public import X86.Pilot.RustAllocNN
public import X86.Code.Placed

/-!
# `Stable_parallel_map_collect_844c19b4` in the program over its task's contract (X86/Auto generic wrapper)

`X86.Auto.MCFilled.specT` at its address, over the task's own contract: the task's program theorem `filledTask`; the
precondition `MCPreT` (`MCPreI` and the caller's `TaskOk`) over `Filled.Pre` and `Filled.Post`; no other hypothesis.
-/

namespace X86.Pilot

@[expose] public section

open X86.Auto X86.Auto.MCFilled in
/-- **`map_collect` (`844c19b4`) on one thread**, its task's contract `Filled.Pre`/`Filled.Post`. -/
theorem mapCollectFilledT [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {D S : Nat} (hD : 144 ≤ D) {ro : MachineData → List (BitVec 64 × Nat)}
    {R : MachineData → Nat → DataMem → BitVec 64 → Prop}
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < 8, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      R m i d a → R m i d' a) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_map_collect_844c19b4.offset)
      (MCPreT W S 8 8 task ro Filled.Pre Filled.Post R D) (MCPostL 8 8 48 (D + S) R) :=
  specT (X86.Code.F.Stable_parallel_map_collect_844c19b4.placed h) hlibc.fsKept
    (DispatchKit.dispatchSpecI_of h hlibc hD)
    (Spec.at_entry (X86.Code.F.New_call_02b4ebba.placed h) X86.Code.F.New_call_02b4ebba.entry_at
      (filledTask h)) hR
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h)
      X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) hlibc.mallocOk hlibc.posixMemalignOk))

end

end X86.Pilot

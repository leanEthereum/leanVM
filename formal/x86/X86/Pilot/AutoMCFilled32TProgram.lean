module

public import X86.Auto.MCFilled32
public import X86.Pilot.Program
public import X86.Pilot.RustAllocNN
public import X86.Code.Placed

/-!
# `Stable_parallel_map_collect_e311b386` in the program over its task's contract (X86/Auto generic wrapper)

`X86.Auto.MCFilled32.specT` at its address, over the task's own contract: the task's program theorem `filled32Task`; the
precondition `MCPreT` (`MCPreI` and the caller's `TaskOk`) over `Filled32.Pre` and `Filled32.Post`; no other hypothesis.
-/

namespace X86.Pilot

@[expose] public section

open X86.Auto X86.Auto.MCFilled32 in
/-- **`map_collect` (`e311b386`) on one thread**, its task's contract `Filled32.Pre`/`Filled32.Post`. -/
theorem mapCollectFilled32T [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {D S : Nat} (hD : 144 ≤ D) {ro : MachineData → List (BitVec 64 × Nat)}
    {R : MachineData → Nat → DataMem → BitVec 64 → Prop}
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < 32, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      R m i d a → R m i d' a) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_map_collect_e311b386.offset)
      (MCPreT W S 32 8 task ro Filled32.Pre Filled32.Post R D) (MCPostL 32 8 48 (D + S) R) :=
  specT (X86.Code.F.Stable_parallel_map_collect_e311b386.placed h) hlibc.fsKept
    (DispatchKit.dispatchSpecI_of h hlibc hD)
    (Spec.at_entry (X86.Code.F.New_call_2d27f094.placed h) X86.Code.F.New_call_2d27f094.entry_at
      (filled32Task h)) hR
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h)
      X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) hlibc.mallocOk hlibc.posixMemalignOk))

end

end X86.Pilot

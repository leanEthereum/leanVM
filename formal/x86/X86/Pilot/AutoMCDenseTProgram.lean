module

public import X86.Auto.MCDense
public import X86.Pilot.Program
public import X86.Pilot.RustAllocNN
public import X86.Code.Placed

/-!
# `Stable_parallel_map_collect_ee90acf0` in the program over its task's contract (X86/Auto generic wrapper)

`X86.Auto.MCDense.specT` at its address, over the task's own contract: the task's program theorem
`X86.Pilot.denseTableTask`; the precondition `MCPreT` (`MCPreI` and the caller's `TaskOk`) over
`NC28Model.Pre` and `NC28Model.Post`; no other hypothesis.
-/

namespace X86.Pilot

@[expose] public section

open X86.Auto X86.Auto.MCDense in
/-- **`map_collect` (`ee90acf0`) on one thread**, its task's contract `NC28Model.Pre`/`NC28Model.Post`. -/
theorem mapCollectDenseT [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {D S : Nat} (hD : 144 ≤ D) {ro : MachineData → List (BitVec 64 × Nat)}
    {R : MachineData → Nat → DataMem → BitVec 64 → Prop}
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < 64, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      R m i d a → R m i d' a) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_map_collect_ee90acf0.offset)
      (MCPreT W S 64 32 task ro NC28Model.Pre NC28Model.Post R D) (MCPostL 64 8 80 (D + S) R) :=
  specT (X86.Code.F.Stable_parallel_map_collect_ee90acf0.placed h) hlibc.fsKept
    (DispatchKit.dispatchSpecI_of h hlibc hD)
    (Spec.at_entry (X86.Code.F.New_call_256db43a.placed h) X86.Code.F.New_call_256db43a.entry_at
      (X86.Pilot.denseTableTask h)) hR
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h)
      X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) hlibc.mallocOk hlibc.posixMemalignOk))

end

end X86.Pilot

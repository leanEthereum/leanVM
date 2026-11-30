module

public import X86.Pilot.TWPTail

/-!
# `write_pairs`: the contract

The entry and `malloc` (`entry`, `step38`), the closure and `dispatch` (`step45`), the setup (`step61`), the XOR loop
(`Sym.loop` over the slots left, `turn`, its last turn freeing the slots), the reduction and the return (`tail`).
-/

namespace X86.Pilot.TWP

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DispatchKit
open X86.Code.F.Table_write_pairs

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **The XOR loop**: from the head at slot 0 to the reduction's cut. -/
theorem loop {D k : Nat} {X : Ix} (hp : Placed code k)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) {m : MachineData} (h : Pre D X m)
    {q : BitVec 64} {st : MachineState} (h0 : H78 D k X m q 0 st) : Eventually stepX (A104 D k X m) st :=
  Sym.loop (I := fun n s => ∃ j, n = nT m - j ∧ H78 D k X m q j s) (Q := A104 D k X m)
    (fun _ _ ⟨j, hn, hH⟩ => Eventually.mono (turn hp hfree h hH) fun _ h' => h'.elim .inl fun h2 =>
      .inr ⟨nT m - (j + 1), by have := hH.lt; omega, j + 1, rfl, h2⟩) ⟨0, rfl, h0⟩

/-- **`write_pairs`' contract**: placed anywhere, with `malloc`'s contract (a nonnull block), `free`'s, `dispatch`'s
(`DispatchSpec D`) and the task's (`TaskSpec D X`, `New_call_6` over the per-index semantics `X`). -/
theorem spec {D k : Nat} {X : Ix} (hp : Placed code k)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (NonNull Alloc.MallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) (hd : DispatchSpec D) (hT : TaskSpec D X) :
    Spec (Host.addrOf k) (Pre D X) (Post D X) :=
  fun m h => Eventually.bind (entry hp hmal h) fun _ hA =>
    Eventually.bind (hA.elim (step38 hp h) (Eventually.done _)) fun _ h45 =>
    Eventually.bind (step45 hp hd hT h h45) fun _ h61 =>
    Eventually.bind (step61 hp h h61) fun _ h' => by
      rcases h' with h78 | h104
      · exact Eventually.bind (loop hp hfree h h78) fun _ h104 => tail hp h h104
      · exact tail hp h h104

end

end

end X86.Pilot.TWP

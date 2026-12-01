module

public import X86.Cfg.SpecWNC3B

/-!
# `product::polynomial`'s pool task, every step's writes confined: the item loop's contract

The pilot's loops and contract over `wstepX Alloc.Reg (Wt m)`, the fold's body confined (`BodyOkW`), the callees'
confined contracts.
-/

namespace X86.Pilot.NC3Spec

open X86.Sym X86.Alloc X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks X86.Pilot.NC3Model X86.Pilot.NC3Entry
open X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3Block X86.Pilot.NC3Out

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **The tasks loop**: from task `j`'s head, every task's contribution XORed in, to the fold's end. -/
theorem tasksW {k : Nat} {c : Cf} {BP : MachineData → Prop} (hbody : BodyOkW k c BP) {m : MachineData} (hpre : Pre m)
    (hbp : BP m) {i j : Nat} {d0 : DataMem} {sp bc bp : BitVec 64} (st : MachineState)
    (hT : T67 k c m i j d0 sp bc bp st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => ∃ bc' bp', A385 k c m i d0 sp bc' bp' st') st :=
  Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := fun st' => ∃ bc' bp', A385 k c m i d0 sp bc' bp' st')
    (fun n st => ∃ j bc bp, T67 k c m i j d0 sp bc bp st ∧ n = hiN m i - j)
    (fun _ st ⟨j, bc, bp, hT, hn⟩ => Eventually.monoWX (hbody m hpre hbp i j d0 sp bc bp st hT) fun _ h => h.elim
      (fun ⟨bc', bp', hT'⟩ => .inr ⟨hiN m i - (j + 1), by have := hT.lt; have := hT'.lt; omega, j + 1, bc', bp',
        hT', rfl⟩) .inl)
    ⟨j, bc, bp, hT, rfl⟩

end

end

end X86.Pilot.NC3Spec

module

public import X86.Pilot.NC3Out

/-!
# `product::polynomial`'s pool task (`New_call_3`): the item loop's contract

The items loop (over `e - i`) and each item's tasks loop (over the block's end `- j`), joined by the steps of
`NC3Entry` to `NC3Out` and the callees' contracts (`posix_memalign`, `memset`, `stable_parallel::block`), for any fold
contribution `c` the fold's body realizes under its precondition `BP` (`BodyOk`, from directive 67 to 67 or 385).
-/

namespace X86.Pilot.NC3Spec

open X86.Sym X86.Alloc X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks X86.Pilot.NC3Model X86.Pilot.NC3Entry
open X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3Block X86.Pilot.NC3Out

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The tasks loop**: from task `j`'s head, every task's contribution XORed in, to the fold's end. -/
theorem tasks {k : Nat} {c : Cf} {BP : MachineData → Prop} (hbody : BodyOk k c BP) {m : MachineData} (hpre : Pre m)
    (hbp : BP m) {i j : Nat} {d0 : DataMem} {sp bc bp : BitVec 64} (st : MachineState)
    (hT : T67 k c m i j d0 sp bc bp st) :
    Eventually stepX (fun st' => ∃ bc' bp', A385 k c m i d0 sp bc' bp' st') st :=
  Sym.loop (Q := fun st' => ∃ bc' bp', A385 k c m i d0 sp bc' bp' st')
    (fun n st => ∃ j bc bp, T67 k c m i j d0 sp bc bp st ∧ n = hiN m i - j)
    (fun _ st ⟨j, bc, bp, hT, hn⟩ => Eventually.mono (hbody m hpre hbp i j d0 sp bc bp st hT) fun _ h => h.elim
      (fun ⟨bc', bp', hT'⟩ => .inr ⟨hiN m i - (j + 1), by have := hT.lt; have := hT'.lt; omega, j + 1, bc', bp',
        hT', rfl⟩) .inl)
    ⟨j, bc, bp, hT, rfl⟩

end

end X86.Pilot.NC3Spec

module

public import X86.Pilot.NC3Out

/-!
# `product::polynomial`'s pool task (`New_call_3`): the item loop's contract

The items loop (over `e - i`) and each item's tasks loop (over the block's end `- j`), joined by the steps of
`NC3Entry` to `NC3Out` and the callees' contracts (`posix_memalign`, `memset`, `stable_parallel::block`), for any fold
contribution `c` the fold's body realizes under its precondition `BP` (`BodyOk`, from directive 67 to 67 or 385).
-/

namespace X86.Pilot.NC3Spec

open X86.Sym X86.Alloc X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model X86.Pilot.NC3Entry
open X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3Block X86.Pilot.NC3Out

@[expose] public section

variable [AllocModel] [XHost]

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

/-- **An item**: from its head, its output written, to the next item's head or the exit. -/
theorem item {k : Nat} (hp : Placed X86.Code.F.New_call_3.code k) {c : Cf} {BP : MachineData → Prop}
    (hbody : BodyOk k c BP) (hpm : Spec (Labels.label "posix_memalign") PosixMemalignPre RustAllocNN.PmOk)
    (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hbl : Spec (Labels.label blockL) Block.Pre Block.Post) {m : MachineData} (hpre : Pre m) (hbp : BP m)
    {i : Nat} (st : MachineState) (hH : H36 k c m i st) :
    Eventually stepX (fun st' => H36 k c m (i + 1) st' ∨ X403 k c m st') st :=
  Eventually.bind (istep hp hpm hpre st hH) fun st1 ⟨_, h1⟩ =>
    Eventually.bind (astep hp hms hpre st1 h1) fun st2 h2 =>
      Eventually.bind (mstep hp hbl hpre st2 h2) fun st3 h3 =>
        Eventually.bind (bstep hp hpre st3 h3) fun st4 h4 =>
          Eventually.bind (h4.elim (fun hT => tasks hbody hpre hbp st4 hT) fun hA => .done _ ⟨_, _, hA⟩)
            fun st5 ⟨_, _, h5⟩ => nstep hp hpre st5 h5

/-- **The contract**: placed anywhere, the task writes each item's output, `out[i]` the bits and the sums, the sums
the XOR over the block's tasks of their contributions `c`, given the fold's body (`BodyOk`) and the callees'
contracts. -/
theorem spec {k : Nat} (hp : Placed X86.Code.F.New_call_3.code k) {c : Cf} {BP : MachineData → Prop}
    (hbody : BodyOk k c BP) (hpm : Spec (Labels.label "posix_memalign") PosixMemalignPre RustAllocNN.PmOk)
    (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hbl : Spec (Labels.label blockL) Block.Pre Block.Post) :
    Spec (Host.addrOf k) (fun m => Pre m ∧ BP m) (Post c) := by
  intro m ⟨hpre, hbp⟩
  refine Eventually.bind (entry hp (c := c) hpre) fun st h => h.elim (fun hH => ?_) fun hX => exit hp hpre st hX
  refine Sym.loop (Q := Ret c m) (fun n st => ∃ i, H36 k c m i st ∧ n = eOf m - i) (fun n st hI => ?_) ⟨_, hH, rfl⟩
  obtain ⟨i, hH, hn⟩ := hI
  have hlt := hH.it.lt
  exact Eventually.bind (item hp hbody hpm hms hbl hpre hbp st hH) fun st1 h => h.elim
    (fun hH' => .done _ (.inr ⟨eOf m - (i + 1), by omega, i + 1, hH', rfl⟩))
    fun hX => Eventually.mono (exit hp hpre st1 hX) fun _ h => .inl h

end

end X86.Pilot.NC3Spec

module

public import X86.Pilot.NC4Steps3

/-!
# `skip::sums`' pool task (`New_call_4`): the task loop's contract

The items loop (over `e - i`) and each item's tasks loop (over the block's end `- j`), joined by the steps of
`NC4Steps1` to `NC4Steps3` and the callees' contracts (`memset`, `stable_parallel::block`, `memcpy`), for any fold
contribution `c` the fold's body realizes under its precondition `BP` (`BodyOk`, from directive 48 to 48 or 495).
-/

namespace X86.Pilot.NC4Spec

open X86.Sym X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1 X86.Pilot.NC4Steps2 X86.Pilot.NC4Steps3

@[expose] public section

section
variable [Host]

/-- **The tasks loop**: from task `j`'s head, every task's contribution XORed in, to the fold's end. -/
theorem tasks {k : Nat} {c : Cf} {BP : MachineData → Prop} (hbody : BodyOk k c BP) {m : MachineData} (hpre : Pre m)
    (hbp : BP m) {i j : Nat} (st : MachineState) (hT : T48 k c m i j st) :
    Eventually (step1 Host.exe) (A495 k c m i) st :=
  Sym.loop (Q := A495 k c m i) (fun n st => ∃ j, T48 k c m i j st ∧ n = hiN m i - j)
    (fun _ st ⟨j, hT, hn⟩ => Eventually.mono (hbody m hpre hbp i j st hT) fun _ h => h.elim
      (fun hT' => .inr ⟨hiN m i - (j + 1), by have := hT.lt; have := hT'.lt; omega, j + 1, hT', rfl⟩) .inl)
    ⟨j, hT, rfl⟩

/-- **An item**: from its head, its output written, to the next item's head or the exit. -/
theorem item {k : Nat} (hp : Placed X86.Code.F.New_call_4.code k) {c : Cf} {BP : MachineData → Prop}
    (hbody : BodyOk k c BP) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hbl : Spec (Labels.label blockL) Block.Pre Block.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {m : MachineData} (hpre : Pre m) (hbp : BP m)
    {i : Nat} (st : MachineState) (hH : H32 k c m i st) :
    Eventually (step1 Host.exe) (fun st' => H32 k c m (i + 1) st' ∨ X516 k c m st') st :=
  Eventually.bind (mstep hp hms hpre st hH) fun st1 h1 =>
    Eventually.bind (kstep hp hbl hpre st1 h1) fun st2 h2 =>
      Eventually.bind (bstep hp hpre st2 h2) fun st3 h3 =>
        Eventually.bind (h3.elim (fun hT => tasks hbody hpre hbp st3 hT) fun hA => .done _ hA) fun st4 h4 =>
          Eventually.bind (cstep hp hmc hpre st4 h4) fun st5 h5 =>
            Eventually.bind (dstep hp hmc hpre st5 h5) fun st6 h6 => nstep hp hpre st6 h6

/-- **The contract**: placed anywhere, the task writes each item's output, `out[i]` the XOR over the block's tasks of
their contributions `c`, given the fold's body (`BodyOk`) and the callees' contracts. -/
theorem spec {k : Nat} (hp : Placed X86.Code.F.New_call_4.code k) {c : Cf} {BP : MachineData → Prop}
    (hbody : BodyOk k c BP) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hbl : Spec (Labels.label blockL) Block.Pre Block.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) :
    Spec (Host.addrOf k) (fun m => Pre m ∧ BP m) (Post c) := by
  intro m ⟨hpre, hbp⟩
  refine Eventually.bind (entry hp (c := c) hpre) fun st h => h.elim (fun hH => ?_) fun hX => exit hp hpre st hX
  refine Sym.loop (Q := Ret c m) (fun n st => ∃ i, H32 k c m i st ∧ n = eOf m - i) (fun n st hI => ?_) ⟨_, hH, rfl⟩
  obtain ⟨i, hH, hn⟩ := hI
  have hlt := hH.it.lt
  exact Eventually.bind (item hp hbody hms hbl hmc hpre hbp st hH) fun st1 h => h.elim
    (fun hH' => .done _ (.inr ⟨eOf m - (i + 1), by omega, i + 1, hH', rfl⟩))
    fun hX => Eventually.mono (exit hp hpre st1 hX) fun _ h => .inl h

end

end

end X86.Pilot.NC4Spec

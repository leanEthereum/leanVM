module

public import X86.Pilot.MessageSteps13

/-!
# The pool task of `constraints::message_joined`: its contract

The items loop (`H22`, over `e - i`), each item's tasks loop (`T52`, over `hi - t`), each task's vectors loop
(`B90`, over `end - b`), each vector's three sums (`E147`, over `3 - e`) and each sum's pairs loop (`G176`, over
`width / 2 - g`), joined by the steps of `MessageSteps*` and the callees' contracts: `block`, `memset`, `partial`,
`F128x8::mul_unreduced`, `Acc8::reduce`.
-/

namespace X86.Pilot.MessageSpec

open X86.Sym X86.Code.F.New_call_14 X86.Pilot.MessageWalks X86.Pilot.MessageModel X86.Pilot.MessageSteps
open X86.Pilot.MessageSteps2 X86.Pilot.MessageSteps3 X86.Pilot.MessageSteps4 X86.Pilot.MessageSteps5
open X86.Pilot.MessageSteps6 X86.Pilot.MessageSteps8 X86.Pilot.MessageSteps10 X86.Pilot.MessageSteps11
open X86.Pilot.MessageSteps12 X86.Pilot.MessageSteps13

@[expose] public section

section
variable [Host]

/-- **The pairs loop**: from pair `g`'s head, every pair's product summed, to the sum's `reduce`. -/
theorem pairs {k : Nat} (hp : Placed code k) (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post) {m : MachineData} (hpre : Pre m)
    {i t b e g : Nat} (st : MachineState) (hG : G176 k m i t b e g st) :
    Eventually (step1 Host.exe) (R349 k m i t b e) st :=
  Sym.loop (Q := R349 k m i t b e) (fun n st => ∃ g, G176 k m i t b e g st ∧ n = wd m / 2 - g)
    (fun _ st ⟨g, hG, hn⟩ => Eventually.bind (gstep hp hmul hpre st hG) fun st1 hA =>
      Eventually.mono (astep hp hred hpre st1 hA) fun _ h => h.elim
        (fun hG' => .inr ⟨wd m / 2 - (g + 1), by have := hG.pg.g2; omega, g + 1, hG', rfl⟩) .inl) ⟨g, hG, rfl⟩

/-- **A sum**: from its head, the vector's term added to its accumulator; the next sum, vector or task's end. -/
theorem sum {k : Nat} (hp : Placed code k) (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post) {m : MachineData} (hpre : Pre m)
    {i t b e : Nat} (st : MachineState) (hE : E147 k m i t b e st) :
    Eventually (step1 Host.exe) (fun st' => E147 k m i t b (e + 1) st' ∨ B90 k m i t (b + 1) st' ∨ S402 k m i t st')
      st :=
  Eventually.bind (estep hp hred hpre st hE) fun st1 h =>
    Eventually.bind (h.elim (fun hR => .done _ hR) (pairs hp hmul hred hpre st1)) fun st2 hR =>
      Eventually.bind (dstep hp hmul hpre st2 hR) fun st3 hD => fstep hp hpre st3 hD

/-- **A vector's sums**: from sum `e`'s head, the remaining sums, to the next vector or the task's end. -/
theorem sums {k : Nat} (hp : Placed code k) (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post) {m : MachineData} (hpre : Pre m)
    {i t b e : Nat} (st : MachineState) (hE : E147 k m i t b e st) :
    Eventually (step1 Host.exe) (fun st' => B90 k m i t (b + 1) st' ∨ S402 k m i t st') st :=
  Sym.loop (Q := fun st' => B90 k m i t (b + 1) st' ∨ S402 k m i t st')
    (fun n st => ∃ e, E147 k m i t b e st ∧ n = 3 - e)
    (fun _ st ⟨e, hE, hn⟩ => Eventually.mono (sum hp hmul hred hpre st hE) fun _ h => h.elim
      (fun hE' => .inr ⟨3 - (e + 1), by have := hE'.sb.e3; omega, e + 1, hE', rfl⟩) .inl) ⟨e, hE, rfl⟩

/-- **The vectors loop**: from vector `b`'s head, every vector's terms accumulated, to the task's end. -/
theorem vectors {k : Nat} (hp : Placed code k)
    (hpart : Spec (Labels.label partialL) Partial16.Pre Partial16.Post)
    (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post) {m : MachineData} (hpre : Pre m)
    {i t b : Nat} (st : MachineState) (hB : B90 k m i t b st) : Eventually (step1 Host.exe) (S402 k m i t) st :=
  Sym.loop (Q := S402 k m i t) (fun n st => ∃ b, B90 k m i t b st ∧ n = bE m t - b)
    (fun _ st ⟨b, hB, hn⟩ => Eventually.bind (nstep hp hpart hpre st hB) fun st1 h =>
      Eventually.bind (h.elim (rstep hp hpre st1) (qstep hp hpre st1)) fun st2 hE =>
        Eventually.mono (sums hp hmul hred hpre st2 hE) fun _ h => h.elim
          (fun hB' => .inr ⟨bE m t - (b + 1), by have := hB.vb.b2; omega, b + 1, hB', rfl⟩) .inl) ⟨b, hB, rfl⟩

/-- **The tasks loop**: from task `t`'s head, every task's sums added, past the item's tasks. -/
theorem tasks {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hpart : Spec (Labels.label partialL) Partial16.Pre Partial16.Post)
    (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post) {m : MachineData} (hpre : Pre m)
    {i t : Nat} (st : MachineState) (hT : T52 k m i t st) : Eventually (step1 Host.exe) (O467 k m i) st :=
  Sym.loop (Q := O467 k m i) (fun n st => ∃ t, T52 k m i t st ∧ n = hiT m i - t)
    (fun _ st ⟨t, hT, hn⟩ => Eventually.bind (tstep hp hms hpre st hT) fun st1 hM =>
      Eventually.bind (mstep hp hpre st1 hM) fun st2 h =>
        Eventually.bind (h.elim (vectors hp hpart hmul hred hpre st2) fun hS => .done _ hS) fun st3 hS =>
          Eventually.mono (sstep hp hpre st3 hS) fun _ h => h.elim
            (fun hT' => .inr ⟨hiT m i - (t + 1), by have := hT.tk.t2; omega, t + 1, hT', rfl⟩) .inl) ⟨t, hT, rfl⟩

/-- **The contract**: placed anywhere, the task writes each item's three sums to its output slot, `block`,
`memset`, `partial`, `mul_unreduced` and `reduce` taken by their contracts. -/
theorem spec {k : Nat} (hp : Placed code k) (hbl : Spec (Labels.label blockL) Block.Pre Block.Post)
    (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hpart : Spec (Labels.label partialL) Partial16.Pre Partial16.Post)
    (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hpre) fun st h => h.elim (fun hH => ?_) fun hX => exit hp hpre st hX
  refine Sym.loop (Q := Ret m) (fun n st => ∃ i, H22 k m i st ∧ n = eOf m - i) (fun n st hI => ?_) ⟨_, hH, rfl⟩
  obtain ⟨i, hH, hn⟩ := hI
  have hlt := hH.lt
  exact Eventually.bind (hstep hp hbl hpre st hH) fun st1 hA => Eventually.bind (bstep hp hpre st1 hA) fun st2 h =>
    Eventually.bind (h.elim (tasks hp hms hpart hmul hred hpre st2) fun hO => .done _ hO) fun st3 hO =>
      Eventually.bind (ostep hp hpre st3 hO) fun st4 h => h.elim
        (fun hH' => .done _ (.inr ⟨eOf m - (i + 1), by omega, i + 1, hH', rfl⟩))
        fun hX => Eventually.mono (exit hp hpre st4 hX) fun _ h => .inl h

end

end

end X86.Pilot.MessageSpec

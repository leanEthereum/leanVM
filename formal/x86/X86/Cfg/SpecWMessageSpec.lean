module

public import X86.Cfg.SpecWMessageD

/-!
# The pool task of `constraints::message_joined`, every step's writes confined: the contract

The pilot's loops and contract over `wstep (Wt m)`, the callees' confined contracts.
-/

namespace X86.Pilot.MessageSpec

open X86.Sym X86.Code.F.New_call_9c1f59df X86.Pilot.MessageWalks X86.Pilot.MessageModel X86.Pilot.MessageSteps
open X86.Pilot.MessageSteps2 X86.Pilot.MessageSteps3 X86.Pilot.MessageSteps4 X86.Pilot.MessageSteps5
open X86.Pilot.MessageSteps6 X86.Pilot.MessageSteps8 X86.Pilot.MessageSteps10 X86.Pilot.MessageSteps11
open X86.Pilot.MessageSteps12 X86.Pilot.MessageSteps13

@[expose] public section

section
variable [XHostV]

/-- **The pairs loop**: from pair `g`'s head, every pair's product summed, to the sum's `reduce`. -/
theorem pairsW {k : Nat} (hp : Placed code k) (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt
    MulUnreduced.Post)
    (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post) {m : MachineData} (hpre : Pre m)
    {i t b e g : Nat} (st : MachineState) (hG : G176 k m i t b e g st) :
    Eventually (wstep (Wt m)) (R349 k m i t b e) st :=
  Sym.loop (tr := wstep (Wt m)) (Q := R349 k m i t b e) (fun n st => ∃ g, G176 k m i t b e g st ∧ n = wd m / 2 - g)
    (fun _ st ⟨g, hG, hn⟩ => Eventually.bindW (gstepW hp hmul hpre st hG) fun st1 hA =>
      Eventually.monoW (astepW hp hred hpre st1 hA) fun _ h => h.elim
        (fun hG' => .inr ⟨wd m / 2 - (g + 1), by have := hG.pg.g2; omega, g + 1, hG', rfl⟩) .inl) ⟨g, hG, rfl⟩

/-- **A sum**: from its head, the vector's term added to its accumulator; the next sum, vector or task's end. -/
theorem sumW {k : Nat} (hp : Placed code k) (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt
    MulUnreduced.Post)
    (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post) {m : MachineData} (hpre : Pre m)
    {i t b e : Nat} (st : MachineState) (hE : E147 k m i t b e st) :
    Eventually (wstep (Wt m)) (fun st' => E147 k m i t b (e + 1) st' ∨ B90 k m i t (b + 1) st' ∨ S402 k m i t st')
      st :=
  Eventually.bindW (estepW hp hred hpre st hE) fun st1 h =>
    Eventually.bindW (h.elim (fun hR => .done _ hR) (pairsW hp hmul hred hpre st1)) fun st2 hR =>
      Eventually.bindW (dstepW hp hmul hpre st2 hR) fun st3 hD => fstepW hp hpre st3 hD

/-- **A vector's sums**: from sum `e`'s head, the remaining sums, to the next vector or the task's end. -/
theorem sumsW {k : Nat} (hp : Placed code k) (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt
    MulUnreduced.Post)
    (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post) {m : MachineData} (hpre : Pre m)
    {i t b e : Nat} (st : MachineState) (hE : E147 k m i t b e st) :
    Eventually (wstep (Wt m)) (fun st' => B90 k m i t (b + 1) st' ∨ S402 k m i t st') st :=
  Sym.loop (tr := wstep (Wt m)) (Q := fun st' => B90 k m i t (b + 1) st' ∨ S402 k m i t st')
    (fun n st => ∃ e, E147 k m i t b e st ∧ n = 3 - e)
    (fun _ st ⟨e, hE, hn⟩ => Eventually.monoW (sumW hp hmul hred hpre st hE) fun _ h => h.elim
      (fun hE' => .inr ⟨3 - (e + 1), by have := hE'.sb.e3; omega, e + 1, hE', rfl⟩) .inl) ⟨e, hE, rfl⟩

/-- **The vectors loop**: from vector `b`'s head, every vector's terms accumulated, to the task's end. -/
theorem vectorsW {k : Nat} (hp : Placed code k)
    (hpart : SpecW (Labels.label partialL) Partial16.Pre Partial16.Wt Partial16.Post)
    (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post)
    (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post) {m : MachineData} (hpre : Pre m)
    {i t b : Nat} (st : MachineState) (hB : B90 k m i t b st) : Eventually (wstep (Wt m)) (S402 k m i t) st :=
  Sym.loop (tr := wstep (Wt m)) (Q := S402 k m i t) (fun n st => ∃ b, B90 k m i t b st ∧ n = bE m t - b)
    (fun _ st ⟨b, hB, hn⟩ => Eventually.bindW (nstepW hp hpart hpre st hB) fun st1 h =>
      Eventually.bindW (h.elim (rstepW hp hpre st1) (qstepW hp hpre st1)) fun st2 hE =>
        Eventually.monoW (sumsW hp hmul hred hpre st2 hE) fun _ h => h.elim
          (fun hB' => .inr ⟨bE m t - (b + 1), by have := hB.vb.b2; omega, b + 1, hB', rfl⟩) .inl) ⟨b, hB, rfl⟩

/-- **The tasks loop**: from task `t`'s head, every task's sums added, past the item's tasks. -/
theorem tasksW {k : Nat} (hp : Placed code k) (hms : SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    (hpart : SpecW (Labels.label partialL) Partial16.Pre Partial16.Wt Partial16.Post)
    (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post)
    (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post) {m : MachineData} (hpre : Pre m)
    {i t : Nat} (st : MachineState) (hT : T52 k m i t st) : Eventually (wstep (Wt m)) (O467 k m i) st :=
  Sym.loop (tr := wstep (Wt m)) (Q := O467 k m i) (fun n st => ∃ t, T52 k m i t st ∧ n = hiT m i - t)
    (fun _ st ⟨t, hT, hn⟩ => Eventually.bindW (tstepW hp hms hpre st hT) fun st1 hM =>
      Eventually.bindW (mstepW hp hpre st1 hM) fun st2 h =>
        Eventually.bindW (h.elim (vectorsW hp hpart hmul hred hpre st2) fun hS => .done _ hS) fun st3 hS =>
          Eventually.monoW (sstepW hp hpre st3 hS) fun _ h => h.elim
            (fun hT' => .inr ⟨hiT m i - (t + 1), by have := hT.tk.t2; omega, t + 1, hT', rfl⟩) .inl) ⟨t, hT, rfl⟩

/-- **The contract**: placed anywhere, the task writes each item's three sums to its output slot, `block`,
`memset`, `partial`, `mul_unreduced` and `reduce` taken by their contracts. -/
theorem specW {k : Nat} (hp : Placed code k) (hbl : SpecW (Labels.label blockL) Block.Pre Block.Wt Block.Post)
    (hms : SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    (hpart : SpecW (Labels.label partialL) Partial16.Pre Partial16.Wt Partial16.Post)
    (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post)
    (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post) :
    SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  refine Eventually.bindW (entryW hp hpre) fun st h => h.elim (fun hH => ?_) fun hX => exitW hp hpre st hX
  refine Sym.loop (tr := wstep (Wt m)) (Q := Ret m) (fun n st => ∃ i, H22 k m i st ∧ n = eOf m - i) (fun n st hI => ?_)
      ⟨_, hH, rfl⟩
  obtain ⟨i, hH, hn⟩ := hI
  have hlt := hH.lt
  exact Eventually.bindW (hstepW hp hbl hpre st hH) fun st1 hA => Eventually.bindW (bstepW hp hpre st1 hA) fun st2 h =>
    Eventually.bindW (h.elim (tasksW hp hms hpart hmul hred hpre st2) fun hO => .done _ hO) fun st3 hO =>
      Eventually.bindW (ostepW hp hpre st3 hO) fun st4 h => h.elim
        (fun hH' => .done _ (.inr ⟨eOf m - (i + 1), by omega, i + 1, hH', rfl⟩))
        fun hX => Eventually.monoW (exitW hp hpre st4 hX) fun _ h => .inl h

end

end

end X86.Pilot.MessageSpec

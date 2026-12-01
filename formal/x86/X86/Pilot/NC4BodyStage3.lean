module

public import X86.Pilot.NC4BodyStage1
public import X86.Pilot.NC4BodySteps15
public import X86.Pilot.NC4Spec

/-!
# `skip::sums`' fold body (`New_call_4`), joined: `BodyOk` and the contract

The sums' loop (`sums`: the byte loop of each turn, `bloop`; the 130 turns), then the whole body from task `j`'s
head: stage 1 (`toM117`), `block_sums`' loops (`loops`), the sums. The contribution is `cF`, the precondition `BPF`:
the closure's, the tables' and `at`'s parts, and each task's.
-/

namespace X86.Pilot.NC4BodyStage3

open X86.Sym X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4BodyModel
open X86.Pilot.NC4BodyModel2 X86.Pilot.NC4BodyModel3 X86.Pilot.NC4BodyModel5 X86.Pilot.NC4BodyModel6
open X86.Pilot.NC4BodyWalks1 X86.Pilot.NC4BodyWalks2 X86.Pilot.NC4BodyStage1 X86.Pilot.NC4BodyStage2
open X86.Pilot.NC4BodySteps12 X86.Pilot.NC4BodySteps13 X86.Pilot.NC4BodySteps14 X86.Pilot.NC4BodySteps15

@[expose] public section

section
variable [XHostV]

/-- **The fold body's precondition**: the closure's, `embed_run`'s tables', the weights', the mixed points' tables',
`at`'s, and each task of the range's. -/
def BPF (m : MachineData) : Prop :=
  BP1 m ∧ BP2 m ∧ BP3 m ∧ BP4 m ∧ BP5 m ∧
    ∀ i j, sOf m ≤ i → i < eOf m → loN m i ≤ j → j < hiN m i → TP m j ∧ TP2 m j ∧ TP5 m j

/-- **The byte loop**: from byte 0 to the product. -/
theorem bloop {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) (hb5 : BP5 m) {i j t : Nat}
    (ht5 : TP5 m j) (st : MachineState) (hH : H442 k c m i j t 0 st) :
    Eventually (stepX) (H460 k c m i j t) st :=
  Sym.loop (Q := H460 k c m i j t) (fun n st => ∃ b, H442 k c m i j t b st ∧ n = nbN m - b)
    (fun _ st ⟨b, hB, hn⟩ => Eventually.mono (bstep hp hpre hb5 ht5 st hB) fun _ h => h.elim
      (fun h' => .inr ⟨nbN m - (b + 1), by have := hB.lb; have := h'.lb; omega, b + 1, h', rfl⟩) .inl)
    ⟨0, hH, rfl⟩

/-- **The sums' loop**: from turn 0's head to the next task's head or the fold's end. -/
theorem sums {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hb4 : BP4 m) (hb5 : BP5 m)
    {i j : Nat} (ht5 : TP5 m j) (st : MachineState) (hH : H381 k cF m i j 0 st) :
    Eventually (stepX) (fun st' => T48 k cF m i (j + 1) st' ∨ A495 k cF m i st') st :=
  Sym.loop (Q := fun st' => T48 k cF m i (j + 1) st' ∨ A495 k cF m i st')
    (fun n st => ∃ t, H381 k cF m i j t st ∧ n = 130 - t)
    (fun _ st ⟨t, hT, hn⟩ => by
      have ht := hT.lt
      refine Eventually.bind (tstep hp hpre hb4 ht5 st hT) fun st1 h1 => ?_
      refine Eventually.bind (h1.elim (fun h => bloop hp hpre hb5 ht5 st1 h) fun h => .done _ h) fun st2 h2 => ?_
      exact Eventually.mono (xstep hp hpre ht5 st2 h2) fun _ h => h.elim
        (fun ⟨h9, h'⟩ => .inr ⟨130 - (t + 1), by omega, t + 1, h', rfl⟩) fun ⟨_, h'⟩ => .inl h')
    ⟨0, hH, rfl⟩

/-- **The fold's body**: from task `j`'s head to the next task's or the fold's end, its contribution `cF`. -/
theorem body {k : Nat} (hp : Placed code k) (hls : Spec (Labels.label lsL) LayerState.Pre LayerState.Post)
    (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (her : Spec (Labels.label erL) EmbedRun.Pre EmbedRun.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) : BodyOk k cF BPF := by
  intro m hpre ⟨hb1, hb2, hb3, hb4, hb5, htk⟩ i j st hT
  obtain ⟨ht1, ht2, ht5⟩ := htk i j hT.it.ge hT.it.lt hT.ge hT.lt
  exact Eventually.bind (toM117 hp hls hms hpre hb1 ht1 st hT) fun st1 h1 =>
    Eventually.bind (loops hp her hmc hpre hb2 hb3 hb4 ht2 st1 h1) fun st2 h2 =>
      Eventually.bind (s367 hp hpre hb1 hb5 st2 h2) fun st3 h3 => sums hp hpre hb4 hb5 ht5 st3 h3

/-- **`skip::sums`' pool task**: each item's output the XOR over its block's tasks of their sums at the mixed
points (`cF`), given the callees' contracts. -/
theorem spec {k : Nat} (hp : Placed code k) (hls : Spec (Labels.label lsL) LayerState.Pre LayerState.Post)
    (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (her : Spec (Labels.label erL) EmbedRun.Pre EmbedRun.Post)
    (hbl : Spec (Labels.label blockL) Block.Pre Block.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) :
    Spec (Host.addrOf k) (fun m => Pre m ∧ BPF m) (Post cF) :=
  NC4Spec.spec hp (body hp hls hms her hmc) hms hbl hmc

end

end

end X86.Pilot.NC4BodyStage3

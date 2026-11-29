module

public import X86.Pilot.NC7Steps21

/-!
# `New_call_7`: a task, and the tasks

`RoundOk`: one round's body, from the round head (314) with `r` to the latch (306) with `r` done; with it the rounds
(`rounds`, to 44), a task (`task`, from its head to the next task's head or the exit) and the tasks (`tasks`).
-/

namespace X86.Pilot.NC7Steps22

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Model X86.Pilot.NC7Inv1
  X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps6
  X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps11 X86.Pilot.NC7Steps15 X86.Pilot.NC7Steps16 X86.Pilot.NC7Steps18
  X86.Pilot.NC7Steps19 X86.Pilot.NC7Steps20 X86.Pilot.NC7Steps21

@[expose] public section

variable [Host] [AllocModel]

/-- One round's body: from the round head with `r` to the latch with round `r` done. -/
def RoundOk (k : Nat) (m : MachineData) : Prop :=
  ∀ g sP uP oP r st, H314 k m g sP uP oP r st → Eventually (step1 Host.exe) (N306 k m g sP uP oP r) st

/-- **The rounds**: from the round head with `r` to 44. -/
theorem rounds {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) (hR : RoundOk k m)
    (hfr : Spec (Labels.label "free") FreePre FreePost) {g : Nat} {sP uP oP : BitVec 64} {r : Nat}
    (st : MachineState) (hH : H314 k m g sP uP oP r st) : Eventually (step1 Host.exe) (F44 k m g sP uP oP) st :=
  Sym.loop (Q := F44 k m g sP uP oP) (fun n st => ∃ r, H314 k m g sP uP oP r st ∧ n = lastOf m + 1 - r)
    (fun _ st ⟨r, hH, hn⟩ => Eventually.bind (hR g sP uP oP r st hH) fun s1 h1 =>
      Eventually.mono (n306 hp hpre s1 h1 hfr) fun _ h => h.elim
        (fun h' => .inr ⟨lastOf m + 1 - (r + 1), by have := h'.rl; omega, r + 1, h', rfl⟩) .inl)
    ⟨r, hH, rfl⟩

/-- **A task**: from its head to the next task's head or the exit. -/
theorem task {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) (hR : RoundOk k m)
    (hca : Spec (Labels.label "calloc") CallocPre (MallocKit.NonNull CallocPost))
    (hfr : Spec (Labels.label "free") FreePre FreePost)
    (htr : Spec (Labels.label trL) Transpose64.Pre Transpose64.Post) {g : Nat} (st : MachineState)
    (hT : TH k m g st) : Eventually (step1 Host.exe) (fun st' => TH k m (g + 1) st' ∨ X593 k m st') st :=
  Eventually.bind (t58 hp hpre st hT hca) fun s1 ⟨_, h1⟩ =>
  Eventually.bind (t74 hp hpre s1 h1 hca) fun s2 ⟨_, h2⟩ =>
  Eventually.bind (inputs hp htr hpre s2 h2) fun s3 h3 =>
  Eventually.bind (o238 hp hpre s3 h3 hca) fun s4 ⟨_, h4⟩ =>
  Eventually.bind (o285 hp hpre s4 h4) fun s5 h5 =>
  Eventually.bind (rounds hp hpre hR hfr s5 h5) fun s6 h6 =>
  t44 hp hpre s6 h6

/-- **The tasks**: from a task's head (or the exit) to the exit. -/
theorem tasks {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) (hR : RoundOk k m)
    (hca : Spec (Labels.label "calloc") CallocPre (MallocKit.NonNull CallocPost))
    (hfr : Spec (Labels.label "free") FreePre FreePost)
    (htr : Spec (Labels.label trL) Transpose64.Pre Transpose64.Post) (st : MachineState)
    (h : (∃ g, TH k m g st) ∨ X593 k m st) : Eventually (step1 Host.exe) (X593 k m) st := by
  rcases h with ⟨g, hT⟩ | hX
  · exact Sym.loop (Q := X593 k m) (fun n st => ∃ g, TH k m g st ∧ n = eOf m - g)
      (fun _ st ⟨g, hT, hn⟩ => Eventually.mono (task hp hpre hR hca hfr htr st hT) fun _ h => h.elim
        (fun h' => .inr ⟨eOf m - (g + 1), by have := h'.hi; omega, g + 1, h', rfl⟩) .inl) ⟨g, hT, rfl⟩
  · exact .done _ hX

end

end X86.Pilot.NC7Steps22

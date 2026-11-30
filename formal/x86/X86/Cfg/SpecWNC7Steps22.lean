module

public import X86.Cfg.SpecWNC7Kit2
public import X86.Cfg.SpecWNC7Walks
public import X86.Cfg.SpecWAlong
public import X86.Pilot.NC7Steps22
public import X86.Cfg.SpecWNC7Steps1
public import X86.Cfg.SpecWNC7Steps10
public import X86.Cfg.SpecWNC7Steps11
public import X86.Cfg.SpecWNC7Steps12
public import X86.Cfg.SpecWNC7Steps13
public import X86.Cfg.SpecWNC7Steps14
public import X86.Cfg.SpecWNC7Steps15
public import X86.Cfg.SpecWNC7Steps16
public import X86.Cfg.SpecWNC7Steps17
public import X86.Cfg.SpecWNC7Steps18
public import X86.Cfg.SpecWNC7Steps2
public import X86.Cfg.SpecWNC7Steps20
public import X86.Cfg.SpecWNC7Steps21
public import X86.Cfg.SpecWNC7Steps3
public import X86.Cfg.SpecWNC7Steps5
public import X86.Cfg.SpecWNC7Steps6
public import X86.Cfg.SpecWNC7Steps7
public import X86.Cfg.SpecWNC7Steps9

/-!
# The Keccak permutation's pool task, every step's writes confined: `NC7Steps22`

`rounds`, `task`, `tasks` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC7Steps22

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Model X86.Pilot.NC7Inv1
  X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps6
  X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps11 X86.Pilot.NC7Steps15 X86.Pilot.NC7Steps16 X86.Pilot.NC7Steps18
  X86.Pilot.NC7Steps19 X86.Pilot.NC7Steps20 X86.Pilot.NC7Steps21
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **The rounds**: from the round head with `r` to 44. -/
theorem roundsW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) (hR : RoundOkW k m)
    (hfr : SpecWX Alloc.Reg (Labels.label "free") FreePre Alloc.OldWin FreePost) {g : Nat} {sP uP oP :
        BitVec 64} {r : Nat}
    (st : MachineState) (hH : H314 k m g sP uP oP r st) : Eventually (wstepX Alloc.Reg (Wt m)) (F44 k m
        g sP uP oP) st :=
  Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := F44 k m g sP uP oP) (fun n st => ∃ r, H314 k m g sP uP oP r st ∧ n =
      lastOf m + 1 - r)
    (fun _ st ⟨r, hH, hn⟩ => Eventually.bindWX (hR g sP uP oP r st hH) fun s1 h1 =>
      Eventually.monoWX (n306W hp hpre s1 h1 hfr) fun _ h => h.elim
        (fun h' => .inr ⟨lastOf m + 1 - (r + 1), by have := h'.rl; omega, r + 1, h', rfl⟩) .inl)
    ⟨r, hH, rfl⟩

/-- **A task**: from its head to the next task's head or the exit. -/
theorem taskW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) (hR : RoundOkW k m)
    (hca : SpecWX Alloc.Reg (Labels.label "calloc") CallocPre Alloc.Win (MallocKit.NonNull CallocPost))
    (hfr : SpecWX Alloc.Reg (Labels.label "free") FreePre Alloc.OldWin FreePost)
    (htr : SpecWX Alloc.Reg (Labels.label trL) Transpose64.Pre Transpose64.Wt Transpose64.Post) {g : Nat}
        (st : MachineState)
    (hT : TH k m g st) : Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => TH k m (g + 1) st' ∨ X593 k m st') st :=
  Eventually.bindWX (t58W hp hpre st hT hca) fun s1 ⟨_, h1⟩ =>
  Eventually.bindWX (t74W hp hpre s1 h1 hca) fun s2 ⟨_, h2⟩ =>
  Eventually.bindWX (inputsW hp htr hpre s2 h2) fun s3 h3 =>
  Eventually.bindWX (o238W hp hpre s3 h3 hca) fun s4 ⟨_, h4⟩ =>
  Eventually.bindWX (o285W hp hpre s4 h4) fun s5 h5 =>
  Eventually.bindWX (roundsW hp hpre hR hfr s5 h5) fun s6 h6 =>
  t44W hp hpre s6 h6

/-- **The tasks**: from a task's head (or the exit) to the exit. -/
theorem tasksW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) (hR : RoundOkW k m)
    (hca : SpecWX Alloc.Reg (Labels.label "calloc") CallocPre Alloc.Win (MallocKit.NonNull CallocPost))
    (hfr : SpecWX Alloc.Reg (Labels.label "free") FreePre Alloc.OldWin FreePost)
    (htr : SpecWX Alloc.Reg (Labels.label trL) Transpose64.Pre Transpose64.Wt Transpose64.Post) (st : MachineState)
    (h : (∃ g, TH k m g st) ∨ X593 k m st) : Eventually (wstepX Alloc.Reg (Wt m)) (X593 k m) st := by
  rcases h with ⟨g, hT⟩ | hX
  · exact Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := X593 k m) (fun n st => ∃ g, TH k m g st ∧ n = eOf m - g)
      (fun _ st ⟨g, hT, hn⟩ => Eventually.monoWX (taskW hp hpre hR hca hfr htr st hT) fun _ h => h.elim
        (fun h' => .inr ⟨eOf m - (g + 1), by have := h'.hi; omega, g + 1, h', rfl⟩) .inl) ⟨g, hT, rfl⟩
  · exact .done _ hX

end

end X86.Pilot.NC7Steps22

end

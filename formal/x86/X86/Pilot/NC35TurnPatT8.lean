module

public import X86.Pilot.NC35TurnPatT7

/-!
# `Terms::project`'s pool task (`New_call_35`): a pattern's turn

`dot_block`'s loop (`dotLoop`, eight turns), the claim scans (`scan1`, `scan2`) and the pattern's turn from the
patterns' loop head (284) to the next pattern's head or 457 (`patTurnOkR`), given R14 `h - 1` at the head, which the
turn keeps. `patLoopR`: the patterns' loop to 457.
-/

namespace X86.Pilot.NC35TurnPatT8

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnPatTC X86.Pilot.NC35TurnPatT0 X86.Pilot.NC35TurnPatT1
open X86.Pilot.NC35TurnPatT2 X86.Pilot.NC35TurnPatT3 X86.Pilot.NC35TurnPatT4 X86.Pilot.NC35TurnPatT6
open X86.Pilot.NC35TurnPatT7

@[expose] public section

variable [AllocModel] [XHost]

/-- **`dot_block`'s loop**: from turn `j` to the pattern's end. -/
theorem dotLoop {k : Nat} (hp : Placed code k)
    (hmbu : Spec (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.PostS) {m : MachineData} (hpre : Pre m)
    (hP : BP m) {t h : Nat} {d0 : DataMem} {A : Alc} {p j : Nat} (st : MachineState)
    (hL : L349 k m t h d0 A p j st) : Eventually (stepX) (Gl k m t h d0 A p) st :=
  Sym.loop (Q := Gl k m t h d0 A p) (fun n st => ∃ j, n = 8 - j ∧ L349 k m t h d0 A p j st)
    (fun _ st ⟨j, hn, hL⟩ => Eventually.bind (step349 hp hmbu hpre hP st hL) fun st1 h1 =>
      Eventually.mono (step371 hp hpre hP st1 h1) fun st' h' =>
        h'.elim (fun h' => .inr ⟨_, by have := hL.lt; have := h'.lt; omega, j + 1, rfl, h'⟩) .inl)
    ⟨j, rfl, hL⟩

/-- **The second claim scan**: from claim `j` to `dot_block` or the pattern's end. -/
theorem scan2 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat}
    {d0 : DataMem} {A : Alc} {p j : Nat} (st : MachineState) (hpc : st.pc = Host.addrOf (k + 315))
    (hS : Sc2 m t h d0 A p j st) :
    Eventually (stepX) (fun st' => L349 k m t h d0 A p 0 st' ∨ Gl k m t h d0 A p st') st :=
  Sym.loop (Q := fun st' => L349 k m t h d0 A p 0 st' ∨ Gl k m t h d0 A p st')
    (fun n st => ∃ j, n = pcN m p + 1 - j ∧ st.pc = Host.addrOf (k + 315) ∧ Sc2 m t h d0 A p j st)
    (fun _ st ⟨j, hn, hpc, hS⟩ => Eventually.bind (step315 hp hpre hP st hpc hS) fun st1 h1 => h1.elim
      (fun ⟨hpc1, hS1, hj⟩ => Eventually.mono (step318 hp hpre hP st1 hpc1 hS1 hj) fun st' h' => h'.elim
        (fun ⟨hpc', hS'⟩ => .inr ⟨_, by have := hS'.le; omega, j + 1, rfl, hpc', hS'⟩) fun h' => .inl (.inr h'))
      fun h1 => .done _ (.inl (.inl h1)))
    ⟨j, rfl, hpc, hS⟩

/-- **The first claim scan**: from claim `j` to `dot_block`, the second scan or the pattern's end. -/
theorem scan1 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat}
    {d0 : DataMem} {A : Alc} {p j : Nat} (st : MachineState) (hpc : st.pc = Host.addrOf (k + 297))
    (hS : Sc m t h d0 A p j st) :
    Eventually (stepX) (fun st' => L349 k m t h d0 A p 0 st' ∨ (st'.pc = Host.addrOf (k + 315) ∧
      Sc2 m t h d0 A p 0 st') ∨ Gl k m t h d0 A p st') st :=
  Sym.loop (Q := fun st' => L349 k m t h d0 A p 0 st' ∨ (st'.pc = Host.addrOf (k + 315) ∧
      Sc2 m t h d0 A p 0 st') ∨ Gl k m t h d0 A p st')
    (fun n st => ∃ j, n = pcN m p + 1 - j ∧ st.pc = Host.addrOf (k + 297) ∧ Sc m t h d0 A p j st)
    (fun _ st ⟨j, hn, hpc, hS⟩ => Eventually.bind (step297 hp hpre hP st hpc hS) fun st1 h1 => h1.elim
      (fun ⟨hpc1, hS1, hj⟩ => Eventually.mono (step300 hp hpre hP st1 hpc1 hS1 hj) fun st' h' => h'.elim
        (fun ⟨hpc', hS'⟩ => .inr ⟨_, by have := hS'.le; omega, j + 1, rfl, hpc', hS'⟩) fun h' => .inl (h'.elim
          (fun h' => .inl h') fun h' => .inr (.inl h')))
      fun h1 => .done _ (.inl (.inr (.inr h1))))
    ⟨j, rfl, hpc, hS⟩

/-- **A pattern's turn** (284 to the next pattern's head or 457), given R14 `h - 1` at the head. -/
theorem patTurnOkR {k : Nat} (hp : Placed code k)
    (hmbu : Spec (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.PostS) {m : MachineData} (hpre : Pre m)
    (hP : BP m) {t h : Nat} {d0 : DataMem} {A : Alc} {p : Nat} (st : MachineState) (hL : L284 k m t h d0 A p st)
    (h14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 h - 1) : Eventually (stepX) (Gl k m t h d0 A p) st := by
  refine Eventually.bind (step284 hp hpre hP st hL h14) fun st1 ⟨hpc1, hS1⟩ => ?_
  refine Eventually.bind (scan1 hp hpre hP st1 hpc1 hS1) fun st2 h2 => ?_
  rcases h2 with h2 | ⟨hpc2, hS2⟩ | h2
  · exact dotLoop hp hmbu hpre hP st2 h2
  · exact Eventually.bind (scan2 hp hpre hP st2 hpc2 hS2) fun st3 h3 =>
      h3.elim (fun h3 => dotLoop hp hmbu hpre hP st3 h3) fun h3 => .done _ h3
  · exact .done _ h2

/-- **The patterns' loop** from pattern `p`'s head (R14 `h - 1`) to 457. -/
theorem patLoopR {k : Nat} (hp : Placed code k)
    (hmbu : Spec (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.PostS) {m : MachineData} (hpre : Pre m)
    (hP : BP m) {t h : Nat} {d0 : DataMem} {A : Alc} {p : Nat} (st : MachineState) (hL : L284 k m t h d0 A p st)
    (h14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 h - 1) : Eventually (stepX) (A457 k m t h d0 A) st :=
  Sym.loop (Q := A457 k m t h d0 A)
    (fun n st => ∃ p, n = paN m - p ∧ L284 k m t h d0 A p st ∧ st.data.regs.get64 .r14 = BitVec.ofNat 64 h - 1)
    (fun _ st ⟨p, hn, hL, h14⟩ => Eventually.mono (patTurnOkR hp hmbu hpre hP st hL h14) fun st' h' =>
      h'.elim (fun ⟨h', h14'⟩ => .inr ⟨_, by have := hL.lt; have := h'.lt; omega, p + 1, rfl, h', h14'⟩) .inl)
    ⟨p, rfl, hL, h14⟩

end

end X86.Pilot.NC35TurnPatT8

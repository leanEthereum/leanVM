module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35TurnPatT8
public import X86.Cfg.SpecWNC35BodyPre2
public import X86.Cfg.SpecWNC35BodyPre4
public import X86.Cfg.SpecWNC35BodyPre5
public import X86.Cfg.SpecWNC35BodyPre6
public import X86.Cfg.SpecWNC35BodyPre8
public import X86.Cfg.SpecWNC35BodyPre9
public import X86.Cfg.SpecWNC35BodyTask
public import X86.Cfg.SpecWNC35TurnPat0
public import X86.Cfg.SpecWNC35TurnPatT0
public import X86.Cfg.SpecWNC35TurnPatT1
public import X86.Cfg.SpecWNC35TurnPatT2
public import X86.Cfg.SpecWNC35TurnPatT3
public import X86.Cfg.SpecWNC35TurnPatT4
public import X86.Cfg.SpecWNC35TurnPatT6
public import X86.Cfg.SpecWNC35TurnPatT7
public import X86.Cfg.SpecWNC35TurnPfx1

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35TurnPatT8`

`dotLoop`, `scan2`, `scan1`, `patTurnOkR` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35TurnPatT8

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnPatTC X86.Pilot.NC35TurnPatT0 X86.Pilot.NC35TurnPatT1
open X86.Pilot.NC35TurnPatT2 X86.Pilot.NC35TurnPatT3 X86.Pilot.NC35TurnPatT4 X86.Pilot.NC35TurnPatT6
open X86.Pilot.NC35TurnPatT7
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **`dot_block`'s loop**: from turn `j` to the pattern's end. -/
theorem dotLoopW {k : Nat} (hp : Placed code k)
    (hmbu : SpecWX Alloc.Reg (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.Wt MbuFrame.PostS) {m :
        MachineData} (hpre : Pre m)
    (hP : BP m) {t h : Nat} {d0 : DataMem} {A : Alc} {p j : Nat} (st : MachineState)
    (hL : L349 k m t h d0 A p j st) : Eventually (wstepX Alloc.Reg (Wt m)) (Gl k m t h d0 A p) st :=
  Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := Gl k m t h d0 A p) (fun n st => ∃ j, n = 8 - j ∧ L349 k m
      t h d0 A p j st)
    (fun _ st ⟨j, hn, hL⟩ => Eventually.bindWX (step349W hp hmbu hpre hP st hL) fun st1 h1 =>
      Eventually.monoWX (step371W hp hpre hP st1 h1) fun st' h' =>
        h'.elim (fun h' => .inr ⟨_, by have := hL.lt; have := h'.lt; omega, j + 1, rfl, h'⟩) .inl)
    ⟨j, rfl, hL⟩

/-- **The second claim scan**: from claim `j` to `dot_block` or the pattern's end. -/
theorem scan2W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat}
    {d0 : DataMem} {A : Alc} {p j : Nat} (st : MachineState) (hpc : st.pc = Host.addrOf (k + 315))
    (hS : Sc2 m t h d0 A p j st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => L349 k m t h d0 A p 0 st' ∨ Gl k m t h d0 A p st') st :=
  Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := fun st' => L349 k m t h d0 A p 0 st' ∨ Gl k m t h d0 A p st')
    (fun n st => ∃ j, n = pcN m p + 1 - j ∧ st.pc = Host.addrOf (k + 315) ∧ Sc2 m t h d0 A p j st)
    (fun _ st ⟨j, hn, hpc, hS⟩ => Eventually.bindWX (step315W hp hpre hP st hpc hS) fun st1 h1 => h1.elim
      (fun ⟨hpc1, hS1, hj⟩ => Eventually.monoWX (step318W hp hpre hP st1 hpc1 hS1 hj) fun st' h' => h'.elim
        (fun ⟨hpc', hS'⟩ => .inr ⟨_, by have := hS'.le; omega, j + 1, rfl, hpc', hS'⟩) fun h' => .inl (.inr h'))
      fun h1 => .done _ (.inl (.inl h1)))
    ⟨j, rfl, hpc, hS⟩

/-- **The first claim scan**: from claim `j` to `dot_block`, the second scan or the pattern's end. -/
theorem scan1W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat}
    {d0 : DataMem} {A : Alc} {p j : Nat} (st : MachineState) (hpc : st.pc = Host.addrOf (k + 297))
    (hS : Sc m t h d0 A p j st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => L349 k m t h d0 A p 0 st' ∨ (st'.pc = Host.addrOf (k + 315) ∧
      Sc2 m t h d0 A p 0 st') ∨ Gl k m t h d0 A p st') st :=
  Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := fun st' => L349 k m t h d0 A p 0 st' ∨ (st'.pc =
      Host.addrOf (k + 315) ∧
      Sc2 m t h d0 A p 0 st') ∨ Gl k m t h d0 A p st')
    (fun n st => ∃ j, n = pcN m p + 1 - j ∧ st.pc = Host.addrOf (k + 297) ∧ Sc m t h d0 A p j st)
    (fun _ st ⟨j, hn, hpc, hS⟩ => Eventually.bindWX (step297W hp hpre hP st hpc hS) fun st1 h1 => h1.elim
      (fun ⟨hpc1, hS1, hj⟩ => Eventually.monoWX (step300W hp hpre hP st1 hpc1 hS1 hj) fun st' h' => h'.elim
        (fun ⟨hpc', hS'⟩ => .inr ⟨_, by have := hS'.le; omega, j + 1, rfl, hpc', hS'⟩) fun h' => .inl (h'.elim
          (fun h' => .inl h') fun h' => .inr (.inl h')))
      fun h1 => .done _ (.inl (.inr (.inr h1))))
    ⟨j, rfl, hpc, hS⟩

/-- **A pattern's turn** (284 to the next pattern's head or 457). -/
theorem patTurnOkRW {k : Nat} (hp : Placed code k)
    (hmbu : SpecWX Alloc.Reg (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.Wt MbuFrame.PostS) {m :
        MachineData} (hpre : Pre m)
    (hP : BP m) {t h : Nat} {d0 : DataMem} {A : Alc} {p : Nat} (st : MachineState) (hL : L284 k m t h d0 A p st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (Gl k m t h d0 A p) st := by
  refine Eventually.bindWX (step284W hp hpre hP st hL) fun st1 ⟨hpc1, hS1⟩ => ?_
  refine Eventually.bindWX (scan1W hp hpre hP st1 hpc1 hS1) fun st2 h2 => ?_
  rcases h2 with h2 | ⟨hpc2, hS2⟩ | h2
  · exact dotLoopW hp hmbu hpre hP st2 h2
  · exact Eventually.bindWX (scan2W hp hpre hP st2 hpc2 hS2) fun st3 h3 =>
      h3.elim (fun h3 => dotLoopW hp hmbu hpre hP st3 h3) fun h3 => .done _ h3
  · exact .done _ h2

end

end X86.Pilot.NC35TurnPatT8

end

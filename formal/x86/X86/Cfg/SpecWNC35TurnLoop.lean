module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35TurnLoop

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35TurnLoop`

`patLoop`, `ringLoop`, `hTurnOk` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35TurnLoop

open X86.Sym X86.Pilot.NC35Model X86.Pilot.NC35Body X86.Pilot.NC35TurnDefs
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **The patterns' loop**: from pattern `p`'s head to 457. -/
theorem patLoopW {k : Nat} (ht : PatTurnOkW k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat}
    {d0 : DataMem} {A : Alc} {p : Nat} (st : MachineState) (hL : L284 k m t h d0 A p st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (A457 k m t h d0 A) st :=
  Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := A457 k m t h d0 A) (fun n st => ∃ p, n = paN m - p ∧ L284 k
      m t h d0 A p st)
    (fun _ st ⟨p, hn, hL⟩ => Eventually.monoWX (ht m hpre hP t h d0 A p st hL) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := hL.lt; have := h'.lt; omega, p + 1, rfl, h'⟩) .inl)
    ⟨p, rfl, hL⟩

/-- **The rings' loop**: from ring `b`'s head to 592. -/
theorem ringLoopW {k : Nat} (ht : RingTurnOkW k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat}
    {d0 : DataMem} {A : Alc} {b : Nat} (st : MachineState) (hL : L471 k m t h d0 A b st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (A592 k m t h d0 A) st :=
  Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := A592 k m t h d0 A) (fun n st => ∃ b, n = rgN m - b ∧ L471 k
      m t h d0 A b st)
    (fun _ st ⟨b, hn, hL⟩ => Eventually.monoWX (ht m hpre hP t h d0 A b st hL) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := hL.lt; have := h'.lt; omega, b + 1, rfl, h'⟩) .inl)
    ⟨b, rfl, hL⟩

/-- **One turn of the `h` loop**, from its parts. -/
theorem hTurnOkW {k : Nat} (hb : BlkOkW k) (hx : PfxOkW k) (hpi : PatInOkW k) (hpt : PatTurnOkW k) (hri : RingInOkW k)
    (hrt : RingTurnOkW k) (htl : TailOkW k) : HTurnOkW k := by
  intro m hpre hP t h d0 A st hH
  refine Eventually.bindWX (hb m hpre hP t h d0 A st hH) fun st1 h1 => ?_
  refine Eventually.bindWX (hx m hpre hP t h d0 A st1 h1) fun st2 h2 => ?_
  have h3 : Eventually (wstepX Alloc.Reg (Wt m)) (A457 k m t h d0 A) st2 :=
    Eventually.bindWX (hpi m hpre hP t h d0 A st2 h2) fun st3 h3 =>
      h3.elim (fun h3 => patLoopW hpt hpre hP st3 h3) fun h3 => .done _ h3
  refine Eventually.bindWX h3 fun st4 h4 => ?_
  have h5 : Eventually (wstepX Alloc.Reg (Wt m)) (A592 k m t h d0 A) st4 :=
    Eventually.bindWX (hri m hpre hP t h d0 A st4 h4) fun st5 h5 =>
      h5.elim (fun h5 => ringLoopW hrt hpre hP st5 h5) fun h5 => .done _ h5
  exact Eventually.bindWX h5 fun st6 h6 => htl m hpre hP t h d0 A st6 h6

end

end X86.Pilot.NC35TurnLoop

end

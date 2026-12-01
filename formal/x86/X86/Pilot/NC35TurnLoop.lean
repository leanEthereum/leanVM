module

public import X86.Pilot.NC35TurnDefs

/-!
# `Terms::project`'s pool task (`New_call_35`): the `h` loop's turn from its parts

`HTurnOk` from the block (`BlkOk`), `feed`'s prefix (`PfxOk`), the patterns' loop (`PatInOk`, `PatTurnOk`, by
`Sym.loop` over the patterns left), the rings' loop (`RingInOk`, `RingTurnOk`) and the turn's end (`TailOk`).
-/

namespace X86.Pilot.NC35TurnLoop

open X86.Sym X86.Pilot.NC35Model X86.Pilot.NC35Body X86.Pilot.NC35TurnDefs

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The patterns' loop**: from pattern `p`'s head to 457. -/
theorem patLoop {k : Nat} (ht : PatTurnOk k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat}
    {d0 : DataMem} {A : Alc} {p : Nat} (st : MachineState) (hL : L284 k m t h d0 A p st) :
    Eventually (stepX) (A457 k m t h d0 A) st :=
  Sym.loop (Q := A457 k m t h d0 A) (fun n st => ∃ p, n = paN m - p ∧ L284 k m t h d0 A p st)
    (fun _ st ⟨p, hn, hL⟩ => Eventually.mono (ht m hpre hP t h d0 A p st hL) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := hL.lt; have := h'.lt; omega, p + 1, rfl, h'⟩) .inl)
    ⟨p, rfl, hL⟩

/-- **The rings' loop**: from ring `b`'s head to 592. -/
theorem ringLoop {k : Nat} (ht : RingTurnOk k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat}
    {d0 : DataMem} {A : Alc} {b : Nat} (st : MachineState) (hL : L471 k m t h d0 A b st) :
    Eventually (stepX) (A592 k m t h d0 A) st :=
  Sym.loop (Q := A592 k m t h d0 A) (fun n st => ∃ b, n = rgN m - b ∧ L471 k m t h d0 A b st)
    (fun _ st ⟨b, hn, hL⟩ => Eventually.mono (ht m hpre hP t h d0 A b st hL) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := hL.lt; have := h'.lt; omega, b + 1, rfl, h'⟩) .inl)
    ⟨b, rfl, hL⟩

/-- **One turn of the `h` loop**, from its parts. -/
theorem hTurnOk {k : Nat} (hb : BlkOk k) (hx : PfxOk k) (hpi : PatInOk k) (hpt : PatTurnOk k) (hri : RingInOk k)
    (hrt : RingTurnOk k) (htl : TailOk k) : HTurnOk k := by
  intro m hpre hP t h d0 A st hH
  refine Eventually.bind (hb m hpre hP t h d0 A st hH) fun st1 h1 => ?_
  refine Eventually.bind (hx m hpre hP t h d0 A st1 h1) fun st2 h2 => ?_
  have h3 : Eventually (stepX) (A457 k m t h d0 A) st2 :=
    Eventually.bind (hpi m hpre hP t h d0 A st2 h2) fun st3 h3 =>
      h3.elim (fun h3 => patLoop hpt hpre hP st3 h3) fun h3 => .done _ h3
  refine Eventually.bind h3 fun st4 h4 => ?_
  have h5 : Eventually (stepX) (A592 k m t h d0 A) st4 :=
    Eventually.bind (hri m hpre hP t h d0 A st4 h4) fun st5 h5 =>
      h5.elim (fun h5 => ringLoop hrt hpre hP st5 h5) fun h5 => .done _ h5
  exact Eventually.bind h5 fun st6 h6 => htl m hpre hP t h d0 A st6 h6

end

end X86.Pilot.NC35TurnLoop

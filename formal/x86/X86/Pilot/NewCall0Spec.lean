module

public import X86.Pilot.NewCall0Steps3

/-!
# `__aggregate_with`'s witness task (`New_call`): the contract

The loop over `s..e`, joined by the entry (`NewCall0Steps1`) and the store (`NewCall0Steps3`), given the turn
(`NewCall0Model.TurnOk`, from directive 42 to 1628) for an extra precondition `P`, a slot's meaning `RV` and its
blocks `BL`; the turn from the three branches (`ChildOk`, `XmssOk`, `SphOk`).
-/

namespace X86.Pilot.NewCall0Spec

open X86.Sym X86.Code.F.New_call X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0Steps3

@[expose] public section

variable [AllocModel] [XHost]

/-- **A turn**: from its head, its branch and the store, to the next head or the return. -/
theorem turn {k : Nat} (hp : Placed code k) {P : MachineData → Prop} {RV : SlotV} {BL : SlotB}
    (hturn : TurnOk k P RV BL) {m : MachineData} (hpre : Pre m) (hP : P m) {i : Nat} (st : MachineState)
    (hH : At42 k m RV BL i st) : Eventually (stepX) (fun st' => At42 k m RV BL (i + 1) st' ∨ Ret RV BL m st') st :=
  Eventually.bind (hturn m hpre hP i st trivial hH.h) fun st1 h1 =>
    jstep hp hpre hH.h.lo hH.h.hi hH.done hH.h.frame hH.h.cf.kept hH.lv st1 h1

/-- **The contract**: placed anywhere, the task stores at each output slot of `s..e` the result its turn leaves
(words meaning `RV`, blocks `BL` allocated by the task and live), given the turn (`TurnOk`). -/
theorem spec {k : Nat} (hp : Placed code k) {P : MachineData → Prop} {RV : SlotV} {BL : SlotB}
    (hturn : TurnOk k P RV BL) : Spec (Host.addrOf k) (fun m => Pre m ∧ P m) (Post RV BL) := by
  intro m ⟨hpre, hP⟩
  have hturns : ∀ {n : Nat} {st : MachineState}, (∃ i, n = eOf m - i ∧ At42 k m RV BL i st) →
      Eventually (stepX) (Ret RV BL m) st :=
    Sym.loop (Q := Ret RV BL m) (fun n st => ∃ i, n = eOf m - i ∧ At42 k m RV BL i st)
      (fun _ st ⟨i, hn, hH⟩ => Eventually.mono (turn hp hturn hpre hP st hH) fun st' h' =>
        h'.elim (fun h' => .inr ⟨_, by have := hH.h.hi; have := h'.h.hi; omega, i + 1, rfl, h'⟩) .inl)
  refine Eventually.bind (entry hp hpre RV BL) fun st h => ?_
  refine Eventually.mono (h.elim (fun h => hturns ⟨_, rfl, h⟩) fun h => .done _ h) fun st' h' => ?_
  exact ⟨h'.1, h'.2.1, h'.2.2⟩

/-- **The contract from the three branches**: a child's replay and `gen_verify`, a leanXMSS and a leanSPHINCS
signature's hints. -/
theorem spec_of {k : Nat} (hp : Placed code k) {P : MachineData → Prop} {RV : SlotV} {BL : SlotB}
    (hc : ChildOk k P RV BL) (hx : XmssOk k P RV BL) (hs : SphOk k P RV BL) :
    Spec (Host.addrOf k) (fun m => Pre m ∧ P m) (Post RV BL) :=
  spec hp (turnOk_of hc hx hs)

end

end X86.Pilot.NewCall0Spec

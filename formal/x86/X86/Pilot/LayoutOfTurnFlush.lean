module

public import X86.Pilot.LayoutOfTurnS141
public import X86.Pilot.LayoutOfTurnS174

/-!
# `cpu::layout::layout_of`: a flush's steps in `Parts`' shape

Back from the push side's `from_iter` to its `grow_one` or back from the pulled side's (`stepT141P`); back from the
push side's `grow_one` to back from the pulled side's `from_iter` (`stepT145P`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

variable [XHost] [AllocModel]

/-- **`Parts.s141`**: to `G1`, or through the store and the pulled side's `from_iter` to `R2`. -/
theorem stepT141P {k : Nat} (hp : Placed code k)
    (hgo : Spec (Labels.label go18L) (GrowOne.PreNN 8 24) (GrowOne.Post 8 24))
    (hfi : Spec (Labels.label fiL) FI3.Pre FI3PostS) {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem}
    {i : Nat} (st : MachineState) (h : R1 k m t d0 i st) :
    Eventually stepX (fun s => G1 k m t d0 i s ∨ R2 k m t d0 i s) st :=
  (stepT141 hp hgo hpre st h).bind fun s hs => hs.elim (fun g => .done _ (.inl g))
    fun hst => (stepT146 hp hfi hpre s hst).bind fun _ h' => .done _ (.inr h')

/-- **`Parts.s145`**: through the store and the pulled side's `from_iter` to `R2`. -/
theorem stepT145P {k : Nat} (hp : Placed code k) (hfi : Spec (Labels.label fiL) FI3.Pre FI3PostS)
    {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {i : Nat} (st : MachineState)
    (h : G1 k m t d0 i st) : Eventually stepX (R2 k m t d0 i) st :=
  (stepT145 hp hpre st h).bind fun s hs => stepT146 hp hfi hpre s hs

end

end X86.Pilot.LayoutOf

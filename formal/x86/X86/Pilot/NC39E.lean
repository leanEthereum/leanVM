module

public import X86.Pilot.NC39Iface
public import X86.Pilot.NC39ETurn
public import X86.Pilot.NC39ECall

/-!
# `eq_sums`' fold block task: the term loop's step

A term's turn (`NC39ETurn.tstep`), and past the last term the reduction and `field::mul` (`NC39ECall.cstep`).
-/

namespace X86.Pilot.NC39E

open X86.Sym X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The term loop's step**: the next term, or `field::mul`'s return past the last. -/
theorem t160Ok {k : Nat} (hp : Placed code k) (hmul : Spec (Labels.label mulL) FieldMul.Pre FieldMul.Post) :
    NC39Iface.T160Ok k := fun _ hpre _ _ _ _ _ _ st hT =>
  Eventually.bind (NC39ETurn.tstep hp hpre st hT) fun _ ⟨h1, hl1⟩ =>
    h1.elim (fun hT' => .done _ ⟨.inl hT', NC39Iface.Lv.all hl1⟩) fun hR =>
      Eventually.mono (NC39ECall.cstep hp hmul hpre _ hR) fun _ ⟨hA, hl2⟩ =>
        ⟨.inr hA, (NC39Iface.Lv.all hl1).trans (NC39Iface.Lv.all hl2)⟩

end

end X86.Pilot.NC39E

module

public import X86.Pilot.SOCS48e
public import X86.Pilot.SOCS52e

/-!
# `stack_open::commit`: the steps after `add_scalars`' return

`Rest55`: the steps `S55` to `S81`, not yet proved; with `S48` and `S52` they give `SOCCuts.Rest`.
-/

namespace X86.Pilot.SOCCuts

@[expose] public section

section
variable [XHost] [AllocModel]

/-- The steps after `grind`'s return. -/
structure Rest55 (K k : Nat) : Prop where
  s55 : S55 K k
  s60 : S60 K k
  s70 : S70 K k
  s77 : S77 K k
  s81 : S81 K k

theorem Rest55.rest {K k : Nat} (h48 : S48 K k) (h52 : S52 K k) (h : Rest55 K k) : Rest K k :=
  ⟨h48, h52, h.s55, h.s60, h.s70, h.s77, h.s81⟩

end

end

end X86.Pilot.SOCCuts

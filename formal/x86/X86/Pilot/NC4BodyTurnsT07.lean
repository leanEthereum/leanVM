module

public import X86.Pilot.NC4BodyWalks5
public meta import X86.Pilot.NC4BodyWalks5

/-! # `New_call_4`'s sums: `tOk` for 91 to 103, decided -/

namespace X86.Pilot.NC4BodyWalks5

@[expose] public section

theorem tOk07 : ∀ u < 13, tOk (91 + u) = true := by decide +kernel

theorem tOkR07 : ∀ t, 91 ≤ t → t < 104 → tOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 91 + u := ⟨t - 91, by omega⟩
  exact tOk07 u (by omega)

end

end X86.Pilot.NC4BodyWalks5

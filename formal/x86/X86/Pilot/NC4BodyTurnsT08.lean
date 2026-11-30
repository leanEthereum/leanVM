module

public import X86.Pilot.NC4BodyWalks5
public meta import X86.Pilot.NC4BodyWalks5

/-! # `New_call_4`'s sums: `tOk` for 104 to 116, decided -/

namespace X86.Pilot.NC4BodyWalks5

@[expose] public section

theorem tOk08 : ∀ u < 13, tOk (104 + u) = true := by decide +kernel

theorem tOkR08 : ∀ t, 104 ≤ t → t < 117 → tOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 104 + u := ⟨t - 104, by omega⟩
  exact tOk08 u (by omega)

end

end X86.Pilot.NC4BodyWalks5

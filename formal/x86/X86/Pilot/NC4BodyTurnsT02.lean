module

public import X86.Pilot.NC4BodyWalks5
public meta import X86.Pilot.NC4BodyWalks5

/-! # `New_call_4`'s sums: `tOk` for 26 to 38, decided -/

namespace X86.Pilot.NC4BodyWalks5

@[expose] public section

theorem tOk02 : ∀ u < 13, tOk (26 + u) = true := by decide +kernel

theorem tOkR02 : ∀ t, 26 ≤ t → t < 39 → tOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 26 + u := ⟨t - 26, by omega⟩
  exact tOk02 u (by omega)

end

end X86.Pilot.NC4BodyWalks5

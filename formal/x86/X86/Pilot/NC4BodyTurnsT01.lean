module

public import X86.Pilot.NC4BodyWalks5
public meta import X86.Pilot.NC4BodyWalks5

/-! # `New_call_4`'s sums: `tOk` for 13 to 25, decided -/

namespace X86.Pilot.NC4BodyWalks5

@[expose] public section

theorem tOk01 : ∀ u < 13, tOk (13 + u) = true := by decide +kernel

theorem tOkR01 : ∀ t, 13 ≤ t → t < 26 → tOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 13 + u := ⟨t - 13, by omega⟩
  exact tOk01 u (by omega)

end

end X86.Pilot.NC4BodyWalks5

module

public import X86.Pilot.NC4BodyWalks5
public meta import X86.Pilot.NC4BodyWalks5

/-! # `New_call_4`'s sums: `tOk` for 52 to 64, decided -/

namespace X86.Pilot.NC4BodyWalks5

@[expose] public section

theorem tOk04 : ∀ u < 13, tOk (52 + u) = true := by decide +kernel

theorem tOkR04 : ∀ t, 52 ≤ t → t < 65 → tOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 52 + u := ⟨t - 52, by omega⟩
  exact tOk04 u (by omega)

end

end X86.Pilot.NC4BodyWalks5

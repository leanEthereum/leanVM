module

public import X86.Pilot.NC4BodyWalks5
public meta import X86.Pilot.NC4BodyWalks5

/-! # `New_call_4`'s sums: `tOk` for 0 to 12, decided -/

namespace X86.Pilot.NC4BodyWalks5

@[expose] public section

theorem tOk00 : ∀ u < 13, tOk (0 + u) = true := by decide +kernel

theorem tOkR00 : ∀ t, 0 ≤ t → t < 13 → tOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 0 + u := ⟨t - 0, by omega⟩
  exact tOk00 u (by omega)

end

end X86.Pilot.NC4BodyWalks5

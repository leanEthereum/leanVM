module

public import X86.Pilot.NC4BodyWalks5
public meta import X86.Pilot.NC4BodyWalks5

/-! # `New_call_4`'s sums: `tOk` for 78 to 90, decided -/

namespace X86.Pilot.NC4BodyWalks5

@[expose] public section

theorem tOk06 : ∀ u < 13, tOk (78 + u) = true := by decide +kernel

theorem tOkR06 : ∀ t, 78 ≤ t → t < 91 → tOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 78 + u := ⟨t - 78, by omega⟩
  exact tOk06 u (by omega)

end

end X86.Pilot.NC4BodyWalks5

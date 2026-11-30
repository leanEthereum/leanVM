module

public import X86.Pilot.NC4BodyWalks5
public meta import X86.Pilot.NC4BodyWalks5

/-! # `New_call_4`'s sums: `tOk` for 65 to 77, decided -/

namespace X86.Pilot.NC4BodyWalks5

@[expose] public section

theorem tOk05 : ∀ u < 13, tOk (65 + u) = true := by decide +kernel

theorem tOkR05 : ∀ t, 65 ≤ t → t < 78 → tOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 65 + u := ⟨t - 65, by omega⟩
  exact tOk05 u (by omega)

end

end X86.Pilot.NC4BodyWalks5

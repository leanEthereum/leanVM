module

public import X86.Pilot.NC4BodyWalks5
public meta import X86.Pilot.NC4BodyWalks5

/-! # `New_call_4`'s sums: `tOk` for 117 to 129, decided -/

namespace X86.Pilot.NC4BodyWalks5

@[expose] public section

theorem tOk09 : ∀ u < 13, tOk (117 + u) = true := by decide +kernel

theorem tOkR09 : ∀ t, 117 ≤ t → t < 130 → tOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 117 + u := ⟨t - 117, by omega⟩
  exact tOk09 u (by omega)

end

end X86.Pilot.NC4BodyWalks5

module

public import X86.Pilot.NC4BodyWalks5
public meta import X86.Pilot.NC4BodyWalks5

/-! # `New_call_4`'s sums: `xOk` for 26 to 51, decided -/

namespace X86.Pilot.NC4BodyWalks5

@[expose] public section

theorem xOk01 : ∀ u < 26, xOk (26 + u) = true := by decide +kernel

theorem xOkR01 : ∀ t, 26 ≤ t → t < 52 → xOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 26 + u := ⟨t - 26, by omega⟩
  exact xOk01 u (by omega)

end

end X86.Pilot.NC4BodyWalks5

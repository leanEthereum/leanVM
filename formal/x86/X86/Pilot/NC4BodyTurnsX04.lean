module

public import X86.Pilot.NC4BodyWalks5
public meta import X86.Pilot.NC4BodyWalks5

/-! # `New_call_4`'s sums: `xOk` for 104 to 129, decided -/

namespace X86.Pilot.NC4BodyWalks5

@[expose] public section

theorem xOk04 : ∀ u < 26, xOk (104 + u) = true := by decide +kernel

theorem xOkR04 : ∀ t, 104 ≤ t → t < 130 → xOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 104 + u := ⟨t - 104, by omega⟩
  exact xOk04 u (by omega)

end

end X86.Pilot.NC4BodyWalks5

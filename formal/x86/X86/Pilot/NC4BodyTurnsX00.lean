module

public import X86.Pilot.NC4BodyWalks5
public meta import X86.Pilot.NC4BodyWalks5

/-! # `New_call_4`'s sums: `xOk` for 0 to 25, decided -/

namespace X86.Pilot.NC4BodyWalks5

@[expose] public section

theorem xOk00 : ∀ u < 26, xOk (0 + u) = true := by decide +kernel

theorem xOkR00 : ∀ t, 0 ≤ t → t < 26 → xOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 0 + u := ⟨t - 0, by omega⟩
  exact xOk00 u (by omega)

end

end X86.Pilot.NC4BodyWalks5

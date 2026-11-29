module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 87 to 89, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk29 : ∀ u < 3, mOk (87 + u) = true := by decide +kernel

theorem mOkR29 : ∀ t, 87 ≤ t → t < 90 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 87 + u := ⟨t - 87, by omega⟩
  exact mOk29 u (by omega)

end

end X86.Pilot.NC4BodyWalks4

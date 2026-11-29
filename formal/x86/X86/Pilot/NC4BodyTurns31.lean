module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 93 to 95, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk31 : ∀ u < 3, mOk (93 + u) = true := by decide +kernel

theorem mOkR31 : ∀ t, 93 ≤ t → t < 96 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 93 + u := ⟨t - 93, by omega⟩
  exact mOk31 u (by omega)

end

end X86.Pilot.NC4BodyWalks4

module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 12 to 14, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk04 : ∀ u < 3, mOk (12 + u) = true := by decide +kernel

theorem mOkR04 : ∀ t, 12 ≤ t → t < 15 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 12 + u := ⟨t - 12, by omega⟩
  exact mOk04 u (by omega)

end

end X86.Pilot.NC4BodyWalks4

module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 72 to 74, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk24 : ∀ u < 3, mOk (72 + u) = true := by decide +kernel

theorem mOkR24 : ∀ t, 72 ≤ t → t < 75 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 72 + u := ⟨t - 72, by omega⟩
  exact mOk24 u (by omega)

end

end X86.Pilot.NC4BodyWalks4

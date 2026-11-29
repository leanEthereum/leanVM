module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 24 to 26, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk08 : ∀ u < 3, mOk (24 + u) = true := by decide +kernel

theorem mOkR08 : ∀ t, 24 ≤ t → t < 27 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 24 + u := ⟨t - 24, by omega⟩
  exact mOk08 u (by omega)

end

end X86.Pilot.NC4BodyWalks4

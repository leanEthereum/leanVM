module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 30 to 32, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk10 : ∀ u < 3, mOk (30 + u) = true := by decide +kernel

theorem mOkR10 : ∀ t, 30 ≤ t → t < 33 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 30 + u := ⟨t - 30, by omega⟩
  exact mOk10 u (by omega)

end

end X86.Pilot.NC4BodyWalks4

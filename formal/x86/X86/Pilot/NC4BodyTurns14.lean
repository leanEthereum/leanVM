module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 42 to 44, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk14 : ∀ u < 3, mOk (42 + u) = true := by decide +kernel

theorem mOkR14 : ∀ t, 42 ≤ t → t < 45 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 42 + u := ⟨t - 42, by omega⟩
  exact mOk14 u (by omega)

end

end X86.Pilot.NC4BodyWalks4

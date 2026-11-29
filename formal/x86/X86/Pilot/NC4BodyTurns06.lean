module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 18 to 20, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk06 : ∀ u < 3, mOk (18 + u) = true := by decide +kernel

theorem mOkR06 : ∀ t, 18 ≤ t → t < 21 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 18 + u := ⟨t - 18, by omega⟩
  exact mOk06 u (by omega)

end

end X86.Pilot.NC4BodyWalks4

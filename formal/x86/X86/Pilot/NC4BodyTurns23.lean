module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 69 to 71, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk23 : ∀ u < 3, mOk (69 + u) = true := by decide +kernel

theorem mOkR23 : ∀ t, 69 ≤ t → t < 72 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 69 + u := ⟨t - 69, by omega⟩
  exact mOk23 u (by omega)

end

end X86.Pilot.NC4BodyWalks4

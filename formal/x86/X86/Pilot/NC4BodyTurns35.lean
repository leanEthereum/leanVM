module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 105 to 107, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk35 : ∀ u < 3, mOk (105 + u) = true := by decide +kernel

theorem mOkR35 : ∀ t, 105 ≤ t → t < 108 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 105 + u := ⟨t - 105, by omega⟩
  exact mOk35 u (by omega)

end

end X86.Pilot.NC4BodyWalks4

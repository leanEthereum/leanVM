module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 102 to 104, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk34 : ∀ u < 3, mOk (102 + u) = true := by decide +kernel

theorem mOkR34 : ∀ t, 102 ≤ t → t < 105 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 102 + u := ⟨t - 102, by omega⟩
  exact mOk34 u (by omega)

end

end X86.Pilot.NC4BodyWalks4

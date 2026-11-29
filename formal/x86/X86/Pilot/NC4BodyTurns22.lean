module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 66 to 68, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk22 : ∀ u < 3, mOk (66 + u) = true := by decide +kernel

theorem mOkR22 : ∀ t, 66 ≤ t → t < 69 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 66 + u := ⟨t - 66, by omega⟩
  exact mOk22 u (by omega)

end

end X86.Pilot.NC4BodyWalks4

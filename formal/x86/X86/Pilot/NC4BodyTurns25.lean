module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 75 to 77, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk25 : ∀ u < 3, mOk (75 + u) = true := by decide +kernel

theorem mOkR25 : ∀ t, 75 ≤ t → t < 78 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 75 + u := ⟨t - 75, by omega⟩
  exact mOk25 u (by omega)

end

end X86.Pilot.NC4BodyWalks4

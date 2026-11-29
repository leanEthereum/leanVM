module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 90 to 92, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk30 : ∀ u < 3, mOk (90 + u) = true := by decide +kernel

theorem mOkR30 : ∀ t, 90 ≤ t → t < 93 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 90 + u := ⟨t - 90, by omega⟩
  exact mOk30 u (by omega)

end

end X86.Pilot.NC4BodyWalks4

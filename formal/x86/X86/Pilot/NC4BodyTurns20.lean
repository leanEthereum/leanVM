module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 60 to 62, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk20 : ∀ u < 3, mOk (60 + u) = true := by decide +kernel

theorem mOkR20 : ∀ t, 60 ≤ t → t < 63 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 60 + u := ⟨t - 60, by omega⟩
  exact mOk20 u (by omega)

end

end X86.Pilot.NC4BodyWalks4

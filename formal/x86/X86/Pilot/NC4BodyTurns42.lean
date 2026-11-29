module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 126 to 128, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk42 : ∀ u < 3, mOk (126 + u) = true := by decide +kernel

theorem mOkR42 : ∀ t, 126 ≤ t → t < 129 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 126 + u := ⟨t - 126, by omega⟩
  exact mOk42 u (by omega)

end

end X86.Pilot.NC4BodyWalks4

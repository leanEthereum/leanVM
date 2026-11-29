module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 99 to 101, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk33 : ∀ u < 3, mOk (99 + u) = true := by decide +kernel

theorem mOkR33 : ∀ t, 99 ≤ t → t < 102 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 99 + u := ⟨t - 99, by omega⟩
  exact mOk33 u (by omega)

end

end X86.Pilot.NC4BodyWalks4

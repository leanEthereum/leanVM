module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 39 to 41, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk13 : ∀ u < 3, mOk (39 + u) = true := by decide +kernel

theorem mOkR13 : ∀ t, 39 ≤ t → t < 42 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 39 + u := ⟨t - 39, by omega⟩
  exact mOk13 u (by omega)

end

end X86.Pilot.NC4BodyWalks4

module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 45 to 47, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk15 : ∀ u < 3, mOk (45 + u) = true := by decide +kernel

theorem mOkR15 : ∀ t, 45 ≤ t → t < 48 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 45 + u := ⟨t - 45, by omega⟩
  exact mOk15 u (by omega)

end

end X86.Pilot.NC4BodyWalks4

module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 3 to 5, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk01 : ∀ u < 3, mOk (3 + u) = true := by decide +kernel

theorem mOkR01 : ∀ t, 3 ≤ t → t < 6 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 3 + u := ⟨t - 3, by omega⟩
  exact mOk01 u (by omega)

end

end X86.Pilot.NC4BodyWalks4

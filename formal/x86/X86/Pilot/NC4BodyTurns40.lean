module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 120 to 122, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk40 : ∀ u < 3, mOk (120 + u) = true := by decide +kernel

theorem mOkR40 : ∀ t, 120 ≤ t → t < 123 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 120 + u := ⟨t - 120, by omega⟩
  exact mOk40 u (by omega)

end

end X86.Pilot.NC4BodyWalks4

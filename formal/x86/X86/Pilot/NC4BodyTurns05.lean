module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 15 to 17, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk05 : ∀ u < 3, mOk (15 + u) = true := by decide +kernel

theorem mOkR05 : ∀ t, 15 ≤ t → t < 18 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 15 + u := ⟨t - 15, by omega⟩
  exact mOk05 u (by omega)

end

end X86.Pilot.NC4BodyWalks4

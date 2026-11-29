module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 54 to 56, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk18 : ∀ u < 3, mOk (54 + u) = true := by decide +kernel

theorem mOkR18 : ∀ t, 54 ≤ t → t < 57 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 54 + u := ⟨t - 54, by omega⟩
  exact mOk18 u (by omega)

end

end X86.Pilot.NC4BodyWalks4
